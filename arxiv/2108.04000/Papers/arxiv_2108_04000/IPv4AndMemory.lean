module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Chen and Hua Mao, "Efficient algorithms
   for collecting the statistics of large-scale IP address data", arXiv:2108.04000,
   https://arxiv.org/abs/2108.04000 (published version by Hui Liu, Yi Cao, Zehan Cai, Hua Mao,
   and Jie Chen, Computer Science and Information Systems, Vol. 22, No. 3, 927-944, 2025,
   DOI: 10.2298/CSIS241201033L). Original paper copyright (c) 2021-2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical definitions, algorithms, correctness proofs, and complexity bounds formalized in
   Lean 4; no endorsement by the original authors or copyright holders is implied. See
   README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Fintype.Prod

import Mathlib.Data.BitVec
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Sort
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# IPv4 Addressing, 64-Bit Memory Block Geometry, and Top-$k$ IP Statistics

Foundations for the IPv4 sparse-matrix memory-mapping algorithms (TLMB and SSMB) of Jie Chen and
Hua Mao, *Efficient algorithms for collecting the statistics of large-scale IP address data*
(`arXiv:2108.04000`, `ess.tex`, Section 3.1–3.3 intro).

## Main declarations

- **IPv4 address carrier and bijective sparse-matrix index maps**: `Papers.arxiv_2108_04000.IPv4`,
  `Papers.arxiv_2108_04000.card_ipv4`, `Papers.arxiv_2108_04000.card_ipv4_eq_pow`,
  `Papers.arxiv_2108_04000.IPv4.prefix3`, `Papers.arxiv_2108_04000.IPv4.tail3`,
  `Papers.arxiv_2108_04000.IPv4.equivProd`, `Papers.arxiv_2108_04000.IPv4.equivPrefixLast`,
  `Papers.arxiv_2108_04000.tlmbBlockIdx`, `Papers.arxiv_2108_04000.tlmbBlockIdx_injective`,
  `Papers.arxiv_2108_04000.tlmbLayer1Equiv`, `Papers.arxiv_2108_04000.IPv4.equivBlockSlotLast`,
  `Papers.arxiv_2108_04000.ssmbSlotIdx`, `Papers.arxiv_2108_04000.ssmbSlotIdx_injective`,
  `Papers.arxiv_2108_04000.ssmbSlotEquiv`, `Papers.arxiv_2108_04000.IPv4.equivFirstTail`,
  `Papers.arxiv_2108_04000.IPv4.equivFin32`, `Papers.arxiv_2108_04000.IPv4.equivBitVec32`.
- **64-bit memory block geometry**: `Papers.arxiv_2108_04000.wordBytes`,
  `Papers.arxiv_2108_04000.blockElems`, `Papers.arxiv_2108_04000.blockBytes`,
  `Papers.arxiv_2108_04000.counterCapacity`, `Papers.arxiv_2108_04000.blockBytes_eq`,
  `Papers.arxiv_2108_04000.blockBytes_eq_two_kib`, `Papers.arxiv_2108_04000.tlmbLayer1Blocks`,
  `Papers.arxiv_2108_04000.tlmbLayer1Bytes`, `Papers.arxiv_2108_04000.tlmbLayer1Bytes_eq`,
  `Papers.arxiv_2108_04000.dense4DBytes`, `Papers.arxiv_2108_04000.dense4DBytes_eq`,
  `Papers.arxiv_2108_04000.fourLayerPreallocBlocks`,
  `Papers.arxiv_2108_04000.fourLayerPreallocBytes`,
  `Papers.arxiv_2108_04000.dense4DBytes_lt_fourLayerPreallocBytes`.
- **IP flow records, multiplicity maps, and top-$k$ specification**:
  `Papers.arxiv_2108_04000.IPFlowRecord`, `Papers.arxiv_2108_04000.flowAddresses`,
  `Papers.arxiv_2108_04000.distinctIPs`, `Papers.arxiv_2108_04000.distinctPrefixes`,
  `Papers.arxiv_2108_04000.distinctFirstOctets`,
  `Papers.arxiv_2108_04000.card_distinctPrefixes_le_length`,
  `Papers.arxiv_2108_04000.card_distinctPrefixes_le_bound`,
  `Papers.arxiv_2108_04000.card_distinctFirstOctets_le_length`,
  `Papers.arxiv_2108_04000.card_distinctFirstOctets_le_bound`,
  `Papers.arxiv_2108_04000.sum_count_distinctIPs_eq_length`,
  `Papers.arxiv_2108_04000.ipCountPairs`, `Papers.arxiv_2108_04000.IsTopKIPs`,
  `Papers.arxiv_2108_04000.IsSortedTopKIPs`, `Papers.arxiv_2108_04000.isTopKIPs_iff_of_subset`,
  `Papers.arxiv_2108_04000.isTopKIPs_of_perm`, `Papers.arxiv_2108_04000.exists_isSortedTopKIPs`.
- **Radix-indexing discrepancy witnesses**: `Papers.arxiv_2108_04000.tlmbPrintedBlockIdx`,
  `Papers.arxiv_2108_04000.tlmbPrintedBlockIdx_collision`,
  `Papers.arxiv_2108_04000.tlmbPrintedBlockIdx_exceeds_layer1`,
  `Papers.arxiv_2108_04000.ssmbPrintedSlotIdx`,
  `Papers.arxiv_2108_04000.ssmbPrintedSlotIdx_collision_low`,
  `Papers.arxiv_2108_04000.ssmbPrintedSlotIdx_collision_high`.

## Source correspondence

- `ess.tex` (Section 3, lines 157–214):
  - **Section 3.1 (Problem Formulation, lines 160–161)**: `Papers.arxiv_2108_04000.IPFlowRecord`,
    `Papers.arxiv_2108_04000.flowAddresses`, `Papers.arxiv_2108_04000.distinctIPs`,
    `Papers.arxiv_2108_04000.ipCountPairs`, `Papers.arxiv_2108_04000.IsTopKIPs`,
    `Papers.arxiv_2108_04000.IsSortedTopKIPs`.
  - **Section 3.2 (IP Address Statistics Task, lines 163–164)**: `Papers.arxiv_2108_04000.IPv4`,
    `Papers.arxiv_2108_04000.card_ipv4`, `Papers.arxiv_2108_04000.card_ipv4_eq_pow`,
    `Papers.arxiv_2108_04000.IPv4.equivProd`, `Papers.arxiv_2108_04000.IPv4.equivFin32`,
    `Papers.arxiv_2108_04000.IPv4.equivBitVec32`.
  - **Section 3.3 intro & TLMB/SSMB block maps (lines 193–214)**:
    `Papers.arxiv_2108_04000.wordBytes`, `Papers.arxiv_2108_04000.blockElems`,
    `Papers.arxiv_2108_04000.blockBytes`, `Papers.arxiv_2108_04000.counterCapacity`,
    `Papers.arxiv_2108_04000.tlmbLayer1Blocks`, `Papers.arxiv_2108_04000.tlmbLayer1Bytes`,
    `Papers.arxiv_2108_04000.dense4DBytes`, `Papers.arxiv_2108_04000.fourLayerPreallocBlocks`,
    `Papers.arxiv_2108_04000.fourLayerPreallocBytes`,
    `Papers.arxiv_2108_04000.dense4DBytes_lt_fourLayerPreallocBytes`,
    `Papers.arxiv_2108_04000.tlmbBlockIdx`, `Papers.arxiv_2108_04000.tlmbLayer1Equiv`,
    `Papers.arxiv_2108_04000.IPv4.equivBlockSlotLast`, `Papers.arxiv_2108_04000.ssmbSlotIdx`,
    `Papers.arxiv_2108_04000.ssmbSlotEquiv`, `Papers.arxiv_2108_04000.IPv4.equivFirstTail`.
-/

@[expose] public section

namespace Papers.arxiv_2108_04000

section IPv4Carrier

/-- A 32-bit IPv4 address represented by its four dotted-decimal octets in `Fin 256`. -/
@[ext]
structure IPv4 where
  /-- First octet (`0..255`). -/
  a : Fin 256
  /-- Second octet (`0..255`). -/
  b : Fin 256
  /-- Third octet (`0..255`). -/
  c : Fin 256
  /-- Fourth octet (`0..255`). -/
  d : Fin 256
  deriving DecidableEq, Repr

/-- The canonical equivalence between `IPv4` and quadruples of octets in `Fin 256`. -/
def IPv4.equivProd : IPv4 ≃ Fin 256 × Fin 256 × Fin 256 × Fin 256 where
  toFun ip := (ip.a, ip.b, ip.c, ip.d)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem IPv4.equivProd_apply (ip : IPv4) :
    ip.equivProd = (ip.a, ip.b, ip.c, ip.d) :=
  rfl

@[simp]
theorem IPv4.equivProd_symm_apply (x : Fin 256 × Fin 256 × Fin 256 × Fin 256) :
    IPv4.equivProd.symm x = ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩ :=
  rfl

/-- Finite enumeration of all $256^4$ IPv4 addresses via `IPv4.equivProd`. -/
instance : Fintype IPv4 := Fintype.ofEquiv _ IPv4.equivProd.symm

/-- The total number of IPv4 addresses is $256^4$. -/
theorem card_ipv4 : Fintype.card IPv4 = 256 ^ 4 := by
  rw [Fintype.card_congr IPv4.equivProd]
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

/-- The total number of IPv4 addresses is $2^{32}$. -/
theorem card_ipv4_eq_pow : Fintype.card IPv4 = 2 ^ 32 := by
  rw [card_ipv4]
  calc
    (256 : ℕ) ^ 4 = (2 ^ 8) ^ 4 := by norm_num
    _ = 2 ^ 32 := by ring

/-- The first three octets `(a, b, c)` of an IPv4 address. -/
def IPv4.prefix3 (ip : IPv4) : Fin 256 × Fin 256 × Fin 256 :=
  (ip.a, ip.b, ip.c)

/-- Defining formula for `IPv4.prefix3`. -/
theorem IPv4.prefix3_def (ip : IPv4) : ip.prefix3 = (ip.a, ip.b, ip.c) :=
  rfl

@[simp]
theorem IPv4.prefix3_mk (a b c d : Fin 256) :
    IPv4.prefix3 ⟨a, b, c, d⟩ = (a, b, c) :=
  rfl

/-- The last three octets `(b, c, d)` of an IPv4 address. -/
def IPv4.tail3 (ip : IPv4) : Fin 256 × Fin 256 × Fin 256 :=
  (ip.b, ip.c, ip.d)

/-- Defining formula for `IPv4.tail3`. -/
theorem IPv4.tail3_def (ip : IPv4) : ip.tail3 = (ip.b, ip.c, ip.d) :=
  rfl

@[simp]
theorem IPv4.tail3_mk (a b c d : Fin 256) :
    IPv4.tail3 ⟨a, b, c, d⟩ = (b, c, d) :=
  rfl

/-- Equivalence splitting an IPv4 address into its 3-octet prefix and final octet. -/
def IPv4.equivPrefixLast : IPv4 ≃ (Fin 256 × Fin 256 × Fin 256) × Fin 256 where
  toFun ip := (ip.prefix3, ip.d)
  invFun x := ⟨x.1.1, x.1.2.1, x.1.2.2, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem IPv4.equivPrefixLast_apply (ip : IPv4) :
    ip.equivPrefixLast = (ip.prefix3, ip.d) :=
  rfl

@[simp]
theorem IPv4.equivPrefixLast_symm_apply (x : (Fin 256 × Fin 256 × Fin 256) × Fin 256) :
    IPv4.equivPrefixLast.symm x = ⟨x.1.1, x.1.2.1, x.1.2.2, x.2⟩ :=
  rfl

/-- Collision-free radix-256 Layer-1 block index $a \cdot 256 + b \in \mathrm{Fin}\,(256 \cdot 256)$
for the two-layer memory block mapping. -/
def tlmbBlockIdx (a b : Fin 256) : Fin (256 * 256) :=
  ⟨a.val * 256 + b.val, by omega⟩

@[simp]
theorem val_tlmbBlockIdx (a b : Fin 256) :
    (tlmbBlockIdx a b).val = a.val * 256 + b.val :=
  rfl

/-- Injectivity of the radix-256 Layer-1 block index `tlmbBlockIdx`. -/
theorem tlmbBlockIdx_injective {a₁ b₁ a₂ b₂ : Fin 256}
    (h : tlmbBlockIdx a₁ b₁ = tlmbBlockIdx a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hv : a₁.val * 256 + b₁.val = a₂.val * 256 + b₂.val := congrArg Fin.val h
  constructor <;> apply Fin.ext <;> omega

@[simp]
theorem tlmbBlockIdx_inj {a₁ b₁ a₂ b₂ : Fin 256} :
    tlmbBlockIdx a₁ b₁ = tlmbBlockIdx a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨tlmbBlockIdx_injective, fun ⟨ha, hb⟩ ↦ by subst ha hb; rfl⟩

/-- Bijective equivalence between pairs of leading octets and Layer-1 block indices. -/
def tlmbLayer1Equiv : (Fin 256 × Fin 256) ≃ Fin (256 * 256) where
  toFun p := tlmbBlockIdx p.1 p.2
  invFun idx := (⟨idx.val / 256, by omega⟩, ⟨idx.val % 256, by omega⟩)
  left_inv p := by
    apply Prod.ext <;> apply Fin.ext <;> simp only [val_tlmbBlockIdx] <;> omega
  right_inv idx := by
    apply Fin.ext
    simp only [val_tlmbBlockIdx]
    omega

@[simp]
theorem tlmbLayer1Equiv_apply (p : Fin 256 × Fin 256) :
    tlmbLayer1Equiv p = tlmbBlockIdx p.1 p.2 :=
  rfl

@[simp]
theorem tlmbLayer1Equiv_symm_apply (idx : Fin (256 * 256)) :
    tlmbLayer1Equiv.symm idx = (⟨idx.val / 256, by omega⟩, ⟨idx.val % 256, by omega⟩) :=
  rfl

/-- Bijective equivalence mapping an IPv4 address with zero collisions to its Layer-1 block,
Layer-1 slot `c`, and Layer-2 slot `d`. -/
def IPv4.equivBlockSlotLast : IPv4 ≃ (Fin (256 * 256) × Fin 256) × Fin 256 where
  toFun ip := ((tlmbBlockIdx ip.a ip.b, ip.c), ip.d)
  invFun x :=
    let ab := tlmbLayer1Equiv.symm x.1.1
    ⟨ab.1, ab.2, x.1.2, x.2⟩
  left_inv ip := by
    ext <;> simp only [tlmbLayer1Equiv_symm_apply, val_tlmbBlockIdx] <;> omega
  right_inv x := by
    ext
    · simp only [tlmbLayer1Equiv_symm_apply, val_tlmbBlockIdx]; omega
    · rfl
    · rfl

@[simp]
theorem IPv4.equivBlockSlotLast_apply (ip : IPv4) :
    ip.equivBlockSlotLast = ((tlmbBlockIdx ip.a ip.b, ip.c), ip.d) :=
  rfl

@[simp]
theorem IPv4.equivBlockSlotLast_symm_apply (x : (Fin (256 * 256) × Fin 256) × Fin 256) :
    IPv4.equivBlockSlotLast.symm x =
      ⟨(tlmbLayer1Equiv.symm x.1.1).1, (tlmbLayer1Equiv.symm x.1.1).2, x.1.2, x.2⟩ :=
  rfl

/-- Collision-free radix-256 shared-block slot index
$b \cdot 256^2 + c \cdot 256 + d \in \mathrm{Fin}\,(256^3)$ for the single shared memory block
mapping. -/
def ssmbSlotIdx (b c d : Fin 256) : Fin (256 ^ 3) :=
  ⟨b.val * 256 ^ 2 + c.val * 256 + d.val, by
    simp only [Nat.pow_succ, Nat.pow_zero]
    omega⟩

@[simp]
theorem val_ssmbSlotIdx (b c d : Fin 256) :
    (ssmbSlotIdx b c d).val = b.val * 256 ^ 2 + c.val * 256 + d.val :=
  rfl

/-- Injectivity of the radix-256 shared-block slot index `ssmbSlotIdx`. -/
theorem ssmbSlotIdx_injective {b₁ c₁ d₁ b₂ c₂ d₂ : Fin 256}
    (h : ssmbSlotIdx b₁ c₁ d₁ = ssmbSlotIdx b₂ c₂ d₂) :
    b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ := by
  have hv : b₁.val * 256 ^ 2 + c₁.val * 256 + d₁.val =
      b₂.val * 256 ^ 2 + c₂.val * 256 + d₂.val := congrArg Fin.val h
  simp only [Nat.pow_succ, Nat.pow_zero] at hv
  refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩ <;> omega

@[simp]
theorem ssmbSlotIdx_inj {b₁ c₁ d₁ b₂ c₂ d₂ : Fin 256} :
    ssmbSlotIdx b₁ c₁ d₁ = ssmbSlotIdx b₂ c₂ d₂ ↔ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ :=
  ⟨ssmbSlotIdx_injective, fun ⟨hb, hc, hd⟩ ↦ by subst hb hc hd; rfl⟩

/-- Bijective equivalence between triples of trailing octets and shared-block slots. -/
def ssmbSlotEquiv : (Fin 256 × Fin 256 × Fin 256) ≃ Fin (256 ^ 3) where
  toFun p := ssmbSlotIdx p.1 p.2.1 p.2.2
  invFun idx :=
    (⟨idx.val / 256 ^ 2, by have := idx.isLt; simp only [Nat.pow_succ, Nat.pow_zero] at *; omega⟩,
      ⟨(idx.val / 256) % 256, Nat.mod_lt _ (by decide)⟩,
      ⟨idx.val % 256, Nat.mod_lt _ (by decide)⟩)
  left_inv p := by
    rcases p with ⟨b, c, d⟩
    ext <;> simp only [val_ssmbSlotIdx, Nat.pow_succ, Nat.pow_zero] <;> omega
  right_inv idx := by
    apply Fin.ext
    have hlt := idx.isLt
    simp only [val_ssmbSlotIdx, Nat.pow_succ, Nat.pow_zero] at *
    omega

@[simp]
theorem ssmbSlotEquiv_apply (p : Fin 256 × Fin 256 × Fin 256) :
    ssmbSlotEquiv p = ssmbSlotIdx p.1 p.2.1 p.2.2 :=
  rfl

@[simp]
theorem ssmbSlotEquiv_symm_apply (idx : Fin (256 ^ 3)) :
    ssmbSlotEquiv.symm idx =
      (⟨idx.val / 256 ^ 2, by
          have := idx.isLt; simp only [Nat.pow_succ, Nat.pow_zero] at *; omega⟩,
        ⟨(idx.val / 256) % 256, Nat.mod_lt _ (by decide)⟩,
        ⟨idx.val % 256, Nat.mod_lt _ (by decide)⟩) :=
  rfl

/-- Equivalence splitting an IPv4 address into its first octet and its 3-octet tail index. -/
def IPv4.equivFirstTail : IPv4 ≃ Fin 256 × Fin (256 ^ 3) where
  toFun ip := (ip.a, ssmbSlotIdx ip.b ip.c ip.d)
  invFun x :=
    let t := ssmbSlotEquiv.symm x.2
    ⟨x.1, t.1, t.2.1, t.2.2⟩
  left_inv ip := by
    have h : ssmbSlotEquiv.symm (ssmbSlotIdx ip.b ip.c ip.d) = (ip.b, ip.c, ip.d) :=
      ssmbSlotEquiv.left_inv (ip.b, ip.c, ip.d)
    ext
    · rfl
    · exact congrArg Fin.val (congrArg Prod.fst h)
    · exact congrArg Fin.val (congrArg (fun p ↦ p.2.1) h)
    · exact congrArg Fin.val (congrArg (fun p ↦ p.2.2) h)
  right_inv x := by
    ext
    · rfl
    · exact congrArg Fin.val (ssmbSlotEquiv.right_inv x.2)

@[simp]
theorem IPv4.equivFirstTail_apply (ip : IPv4) :
    ip.equivFirstTail = (ip.a, ssmbSlotIdx ip.b ip.c ip.d) :=
  rfl

@[simp]
theorem IPv4.equivFirstTail_symm_apply (x : Fin 256 × Fin (256 ^ 3)) :
    IPv4.equivFirstTail.symm x =
      ⟨x.1, (ssmbSlotEquiv.symm x.2).1, (ssmbSlotEquiv.symm x.2).2.1,
        (ssmbSlotEquiv.symm x.2).2.2⟩ :=
  rfl

/-- Big-endian bijective equivalence between `IPv4` and `Fin (256 ^ 4)`. -/
def IPv4.equivFin32 : IPv4 ≃ Fin (256 ^ 4) where
  toFun ip :=
    ⟨ip.a.val * 256 ^ 3 + ip.b.val * 256 ^ 2 + ip.c.val * 256 + ip.d.val, by
      simp only [Nat.pow_succ, Nat.pow_zero]; omega⟩
  invFun idx :=
    ⟨⟨idx.val / 256 ^ 3, by
        have := idx.isLt; simp only [Nat.pow_succ, Nat.pow_zero] at *; omega⟩,
      ⟨(idx.val / 256 ^ 2) % 256, Nat.mod_lt _ (by decide)⟩,
      ⟨(idx.val / 256) % 256, Nat.mod_lt _ (by decide)⟩,
      ⟨idx.val % 256, Nat.mod_lt _ (by decide)⟩⟩
  left_inv ip := by
    ext <;> dsimp only <;> simp only [Nat.pow_succ, Nat.pow_zero] <;> omega
  right_inv idx := by
    apply Fin.ext
    dsimp only
    have hlt := idx.isLt
    simp only [Nat.pow_succ, Nat.pow_zero] at *
    omega

@[simp]
theorem IPv4.equivFin32_apply (ip : IPv4) :
    ip.equivFin32 =
      ⟨ip.a.val * 256 ^ 3 + ip.b.val * 256 ^ 2 + ip.c.val * 256 + ip.d.val, by
        simp only [Nat.pow_succ, Nat.pow_zero]; omega⟩ :=
  rfl

@[simp]
theorem IPv4.equivFin32_symm_apply (idx : Fin (256 ^ 4)) :
    IPv4.equivFin32.symm idx =
      ⟨⟨idx.val / 256 ^ 3, by
          have := idx.isLt; simp only [Nat.pow_succ, Nat.pow_zero] at *; omega⟩,
        ⟨(idx.val / 256 ^ 2) % 256, Nat.mod_lt _ (by decide)⟩,
        ⟨(idx.val / 256) % 256, Nat.mod_lt _ (by decide)⟩,
        ⟨idx.val % 256, Nat.mod_lt _ (by decide)⟩⟩ :=
  rfl

/-- Big-endian linear order on `IPv4` pulled back along `IPv4.equivFin32`. -/
instance : LinearOrder IPv4 :=
  { LinearOrder.lift' IPv4.equivFin32 IPv4.equivFin32.injective with
    toDecidableEq := inferInstance
    compare_eq_compareOfLessAndEq := fun a b ↦ by
      have h := (LinearOrder.lift' IPv4.equivFin32
        IPv4.equivFin32.injective).compare_eq_compareOfLessAndEq a b
      convert h }

/-- Equivalence between `IPv4` and 32-bit unsigned bitvectors `BitVec 32`. -/
def IPv4.equivBitVec32 : IPv4 ≃ BitVec 32 where
  toFun ip := BitVec.ofFin (Fin.cast (by norm_num : 256 ^ 4 = 2 ^ 32) ip.equivFin32)
  invFun bv := IPv4.equivFin32.symm (Fin.cast (by norm_num : 2 ^ 32 = 256 ^ 4) bv.toFin)
  left_inv ip := by simp
  right_inv bv := by simp

@[simp]
theorem IPv4.equivBitVec32_apply (ip : IPv4) :
    ip.equivBitVec32 = BitVec.ofFin (Fin.cast (by norm_num : 256 ^ 4 = 2 ^ 32) ip.equivFin32) :=
  rfl

@[simp]
theorem IPv4.equivBitVec32_symm_apply (bv : BitVec 32) :
    IPv4.equivBitVec32.symm bv =
      IPv4.equivFin32.symm (Fin.cast (by norm_num : 2 ^ 32 = 256 ^ 4) bv.toFin) :=
  rfl

/-- The unsigned 32-bit integer value of `ip.equivBitVec32` equals `ip.equivFin32.val`. -/
theorem IPv4.toNat_equivBitVec32 (ip : IPv4) :
    ip.equivBitVec32.toNat = ip.equivFin32.val :=
  rfl

/-- Comparison on `IPv4` coincides with comparison on `Fin (256 ^ 4)` via `IPv4.equivFin32`. -/
theorem IPv4.le_iff_equivFin32 (x y : IPv4) : x ≤ y ↔ x.equivFin32 ≤ y.equivFin32 :=
  Iff.rfl

/-- Strict comparison on `IPv4` coincides with strict comparison on `Fin (256 ^ 4)` via
`IPv4.equivFin32`. -/
theorem IPv4.lt_iff_equivFin32 (x y : IPv4) : x < y ↔ x.equivFin32 < y.equivFin32 :=
  Iff.rfl

end IPv4Carrier

section MemoryGeometry

/-- Byte width of a 64-bit pointer or occurrence counter. -/
def wordBytes : ℕ := 8

/-- Number of entries in a single memory block (`256`). -/
def blockElems : ℕ := 256

/-- Byte size of a single memory block (`256 * 8` bytes). -/
def blockBytes : ℕ := blockElems * wordBytes

/-- Maximum occurrence count capacity of a 64-bit unsigned counter (`2 ^ 64`). -/
def counterCapacity : ℕ := 2 ^ 64

/-- Every IPv4 address space size $2^{32}$ is strictly smaller than the 64-bit counter capacity
$2^{64}$. -/
theorem card_ipv4_lt_counterCapacity : Fintype.card IPv4 < counterCapacity := by
  rw [card_ipv4_eq_pow, counterCapacity]
  exact Nat.pow_lt_pow_right (by decide) (by decide)

/-- A single memory block occupies `2048` bytes. -/
theorem blockBytes_eq : blockBytes = 2048 := by
  simp only [blockBytes, blockElems, wordBytes]

/-- A single memory block occupies `2 KiB` (`2 * 1024` bytes). -/
theorem blockBytes_eq_two_kib : blockBytes = 2 * 1024 := by
  rw [blockBytes_eq]

/-- Number of Layer-1 memory blocks in the TLMB representation (`256 * 256`). -/
def tlmbLayer1Blocks : ℕ := 256 * 256

/-- Byte size of the TLMB Layer-1 block table. -/
def tlmbLayer1Bytes : ℕ := tlmbLayer1Blocks * blockBytes

/-- The TLMB Layer-1 table occupies `128 MiB` (`128 * 1024 ^ 2` bytes). -/
theorem tlmbLayer1Bytes_eq : tlmbLayer1Bytes = 128 * 1024 ^ 2 := by
  simp only [tlmbLayer1Bytes, tlmbLayer1Blocks, blockBytes, blockElems, wordBytes]
  norm_num

/-- Number of 64-bit entries in the SSMB shared memory block (`256 ^ 3`). -/
def ssmbBlockElems : ℕ := 256 ^ 3

/-- Byte size of the SSMB shared memory block (`256 ^ 3 * 8` bytes). -/
def ssmbBlockBytes : ℕ := ssmbBlockElems * wordBytes

/-- The SSMB shared memory block occupies `128 MiB` (`128 * 1024 ^ 2` bytes). -/
theorem ssmbBlockBytes_eq : ssmbBlockBytes = 128 * 1024 ^ 2 := by
  simp only [ssmbBlockBytes, ssmbBlockElems, wordBytes]
  norm_num

/-- Byte size of a dense four-dimensional $256^4$ array of 64-bit counters. -/
def dense4DBytes : ℕ := 256 ^ 4 * wordBytes

/-- A dense four-dimensional $256^4$ counter array occupies `32 GiB` (`32 * 1024 ^ 3` bytes). -/
theorem dense4DBytes_eq : dense4DBytes = 32 * 1024 ^ 3 := by
  simp only [dense4DBytes, wordBytes]
  norm_num

/-- Total number of blocks in a fully preallocated four-layer trie of fanout `256`. -/
def fourLayerPreallocBlocks : ℕ := 1 + 256 + 256 ^ 2 + 256 ^ 3

/-- Total byte size of a fully preallocated four-layer trie of fanout `256`. -/
def fourLayerPreallocBytes : ℕ := fourLayerPreallocBlocks * blockBytes

/-- Preallocating all four layers strictly exceeds the `32 GiB` dense 4D counter array. -/
theorem dense4DBytes_lt_fourLayerPreallocBytes : dense4DBytes < fourLayerPreallocBytes := by
  simp only [dense4DBytes, fourLayerPreallocBytes, fourLayerPreallocBlocks, blockBytes, blockElems,
    wordBytes]
  omega

end MemoryGeometry

section FlowAndTopK

/-- An IP flow record pairing an IPv4 address with arbitrary user-behavior attributes. -/
abbrev IPFlowRecord (α : Type*) := IPv4 × α

/-- Extracts the sequence of IPv4 addresses from a list of IP flow records. -/
def flowAddresses {α : Type*} (fd : List (IPFlowRecord α)) : List IPv4 :=
  fd.map Prod.fst

/-- Defining formula for `flowAddresses`. -/
theorem flowAddresses_def {α : Type*} (fd : List (IPFlowRecord α)) :
    flowAddresses fd = fd.map Prod.fst :=
  rfl

@[simp]
theorem flowAddresses_nil {α : Type*} : flowAddresses ([] : List (IPFlowRecord α)) = [] :=
  rfl

@[simp]
theorem flowAddresses_cons {α : Type*} (r : IPFlowRecord α) (fd : List (IPFlowRecord α)) :
    flowAddresses (r :: fd) = r.1 :: flowAddresses fd :=
  rfl

@[simp]
theorem flowAddresses_append {α : Type*} (fd₁ fd₂ : List (IPFlowRecord α)) :
    flowAddresses (fd₁ ++ fd₂) = flowAddresses fd₁ ++ flowAddresses fd₂ := by
  simp [flowAddresses]

@[simp]
theorem length_flowAddresses {α : Type*} (fd : List (IPFlowRecord α)) :
    (flowAddresses fd).length = fd.length := by
  simp [flowAddresses]

@[simp]
theorem mem_flowAddresses {α : Type*} {fd : List (IPFlowRecord α)} {ip : IPv4} :
    ip ∈ flowAddresses fd ↔ ∃ x, (ip, x) ∈ fd := by
  simp [flowAddresses]

/-- The finite set of distinct IPv4 addresses occurring in `P`. -/
def distinctIPs (P : List IPv4) : Finset IPv4 :=
  P.toFinset

/-- Defining formula for `distinctIPs`. -/
theorem distinctIPs_def (P : List IPv4) : distinctIPs P = P.toFinset :=
  rfl

@[simp]
theorem mem_distinctIPs {P : List IPv4} {ip : IPv4} : ip ∈ distinctIPs P ↔ ip ∈ P :=
  List.mem_toFinset

@[simp]
theorem distinctIPs_nil : distinctIPs [] = ∅ :=
  rfl

/-- The finite set of distinct 3-octet prefixes `(a, b, c)` occurring in `P`. -/
def distinctPrefixes (P : List IPv4) : Finset (Fin 256 × Fin 256 × Fin 256) :=
  P.toFinset.image IPv4.prefix3

/-- Defining formula for `distinctPrefixes`. -/
theorem distinctPrefixes_def (P : List IPv4) :
    distinctPrefixes P = P.toFinset.image IPv4.prefix3 :=
  rfl

@[simp]
theorem mem_distinctPrefixes {P : List IPv4} {pre : Fin 256 × Fin 256 × Fin 256} :
    pre ∈ distinctPrefixes P ↔ ∃ ip ∈ P, ip.prefix3 = pre := by
  simp [distinctPrefixes]

/-- The finite set of distinct first octets `a` occurring in `P`. -/
def distinctFirstOctets (P : List IPv4) : Finset (Fin 256) :=
  P.toFinset.image IPv4.a

/-- Defining formula for `distinctFirstOctets`. -/
theorem distinctFirstOctets_def (P : List IPv4) :
    distinctFirstOctets P = P.toFinset.image IPv4.a :=
  rfl

@[simp]
theorem mem_distinctFirstOctets {P : List IPv4} {a : Fin 256} :
    a ∈ distinctFirstOctets P ↔ ∃ ip ∈ P, ip.a = a := by
  simp [distinctFirstOctets]

/-- The number of distinct IPv4 addresses in `P` is at most `P.length`. -/
theorem card_distinctIPs_le_length (P : List IPv4) : (distinctIPs P).card ≤ P.length :=
  List.toFinset_card_le P

/-- The number of distinct 3-octet prefixes in `P` is at most `P.length`. -/
theorem card_distinctPrefixes_le_length (P : List IPv4) :
    (distinctPrefixes P).card ≤ P.length :=
  Finset.card_image_le.trans (List.toFinset_card_le P)

/-- The number of distinct 3-octet prefixes in `P` is at most $256^3$. -/
theorem card_distinctPrefixes_le_bound (P : List IPv4) :
    (distinctPrefixes P).card ≤ 256 ^ 3 := by
  calc
    (distinctPrefixes P).card ≤ Fintype.card (Fin 256 × Fin 256 × Fin 256) :=
      Finset.card_le_univ _
    _ = 256 ^ 3 := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

/-- The number of distinct first octets in `P` is at most `P.length`. -/
theorem card_distinctFirstOctets_le_length (P : List IPv4) :
    (distinctFirstOctets P).card ≤ P.length :=
  Finset.card_image_le.trans (List.toFinset_card_le P)

/-- The number of distinct first octets in `P` is at most `256`. -/
theorem card_distinctFirstOctets_le_bound (P : List IPv4) :
    (distinctFirstOctets P).card ≤ 256 := by
  calc
    (distinctFirstOctets P).card ≤ Fintype.card (Fin 256) := Finset.card_le_univ _
    _ = 256 := Fintype.card_fin 256

/-- Summing the multiplicities of all distinct IPv4 addresses in `P` equals `P.length`. -/
theorem sum_count_distinctIPs_eq_length (P : List IPv4) :
    ∑ ip ∈ distinctIPs P, P.count ip = P.length := by
  induction P with
  | nil => simp [distinctIPs]
  | cons x xs ih =>
    have hcons : distinctIPs (x :: xs) = insert x (distinctIPs xs) := by
      simp [distinctIPs]
    rw [hcons]
    by_cases hx : x ∈ xs
    · have hmem : x ∈ distinctIPs xs := mem_distinctIPs.mpr hx
      rw [Finset.insert_eq_of_mem hmem]
      have hcnt : ∀ ip, (x :: xs).count ip = xs.count ip + if ip = x then 1 else 0 := by
        intro ip
        by_cases hip : ip = x
        · subst hip; simp [List.count_cons_self]
        · rw [List.count_cons_of_ne (Ne.symm hip)]; simp [hip]
      have hite : ∑ ip ∈ distinctIPs xs, (if ip = x then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single x (fun y _ hy ↦ by simp [hy]) (fun h ↦ absurd hmem h)]
        simp
      simp_rw [hcnt, Finset.sum_add_distrib]
      rw [hite, ih, List.length_cons]
    · have hnot : x ∉ distinctIPs xs := mt mem_distinctIPs.mp hx
      rw [Finset.sum_insert hnot]
      have hself : (x :: xs).count x = 1 := by
        rw [List.count_cons_self, List.count_eq_zero.mpr hx]
      have hrest :
          ∑ ip ∈ distinctIPs xs, (x :: xs).count ip = ∑ ip ∈ distinctIPs xs, xs.count ip := by
        refine Finset.sum_congr rfl fun ip hip ↦ ?_
        have hne : ip ≠ x := fun h ↦ hnot (h ▸ hip)
        rw [List.count_cons_of_ne (Ne.symm hne)]
      rw [hself, hrest, ih, List.length_cons]
      omega

/-- Deduplicated list of `(ip, P.count ip)` multiplicity pairs for all distinct IPv4 addresses in
`P`. -/
def ipCountPairs (P : List IPv4) : List (IPv4 × ℕ) :=
  P.dedup.map fun ip ↦ (ip, P.count ip)

/-- Defining formula for `ipCountPairs`. -/
theorem ipCountPairs_def (P : List IPv4) :
    ipCountPairs P = P.dedup.map fun ip ↦ (ip, P.count ip) :=
  rfl

/-- Mapping `Prod.fst` over `ipCountPairs P` yields `P.dedup`. -/
theorem map_fst_ipCountPairs (P : List IPv4) :
    (ipCountPairs P).map Prod.fst = P.dedup := by
  simp [ipCountPairs, Function.comp_def]

/-- The first-coordinate IPv4 addresses in `ipCountPairs P` have no duplicates. -/
theorem nodup_map_fst_ipCountPairs (P : List IPv4) :
    ((ipCountPairs P).map Prod.fst).Nodup := by
  rw [map_fst_ipCountPairs]
  exact P.nodup_dedup

/-- The list `ipCountPairs P` has no duplicate pairs. -/
theorem nodup_ipCountPairs (P : List IPv4) : (ipCountPairs P).Nodup :=
  (nodup_map_fst_ipCountPairs P).of_map Prod.fst

@[simp]
theorem mem_ipCountPairs_iff {P : List IPv4} {p : IPv4 × ℕ} :
    p ∈ ipCountPairs P ↔ p.1 ∈ P ∧ p.2 = P.count p.1 := by
  simp only [ipCountPairs, List.mem_map, List.mem_dedup]
  constructor
  · rintro ⟨ip, hip, rfl⟩
    exact ⟨hip, rfl⟩
  · rintro ⟨hp1, hp2⟩
    refine ⟨p.1, hp1, ?_⟩
    exact Prod.ext rfl hp2.symm

/-- Every pair in `ipCountPairs P` records the exact positive multiplicity of its IP address in
`P`. -/
theorem ipCountPairs_mem_spec {P : List IPv4} {p : IPv4 × ℕ} (hp : p ∈ ipCountPairs P) :
    p.2 = P.count p.1 ∧ 0 < p.2 := by
  obtain ⟨hmem, hcnt⟩ := mem_ipCountPairs_iff.mp hp
  exact ⟨hcnt, hcnt ▸ List.count_pos_iff.mpr hmem⟩

/-- Every IP address appearing in `P` appears with its exact multiplicity in `ipCountPairs P`. -/
theorem mem_ipCountPairs_of_mem {P : List IPv4} {ip : IPv4} (hip : ip ∈ P) :
    (ip, P.count ip) ∈ ipCountPairs P :=
  mem_ipCountPairs_iff.mpr ⟨hip, rfl⟩

/-- The length of `ipCountPairs P` equals the cardinality of `distinctIPs P`. -/
theorem length_ipCountPairs (P : List IPv4) :
    (ipCountPairs P).length = (distinctIPs P).card := by
  simp [ipCountPairs, distinctIPs, List.card_toFinset]

/-- Specification of a valid top-$k$ frequent IPv4 address list for an address stream `P`:
1. The returned IPv4 addresses are pairwise distinct.
2. Every returned pair `(ip, c)` records the exact positive multiplicity `c = P.count ip`.
3. Exactly `min k (distinctIPs P).card` entries are returned.
4. Every IPv4 address occurring in `P` but omitted from the result has multiplicity at most that
   of every returned entry. -/
def IsTopKIPs (P : List IPv4) (k : ℕ) (res : List (IPv4 × ℕ)) : Prop :=
  (res.map Prod.fst).Nodup ∧
  (∀ e ∈ res, e.2 = P.count e.1 ∧ 0 < e.2) ∧
  res.length = min k (distinctIPs P).card ∧
  (∀ e ∈ res, ∀ ip' ∈ P, ip' ∉ res.map Prod.fst → P.count ip' ≤ e.2)

/-- Unfolding equality for `IsTopKIPs`. -/
theorem isTopKIPs_def (P : List IPv4) (k : ℕ) (res : List (IPv4 × ℕ)) :
    IsTopKIPs P k res =
      ((res.map Prod.fst).Nodup ∧
        (∀ e ∈ res, e.2 = P.count e.1 ∧ 0 < e.2) ∧
        res.length = min k (distinctIPs P).card ∧
        (∀ e ∈ res, ∀ ip' ∈ P, ip' ∉ res.map Prod.fst → P.count ip' ≤ e.2)) :=
  rfl

/-- Logical equivalence unfolding `IsTopKIPs`. -/
theorem isTopKIPs_iff {P : List IPv4} {k : ℕ} {res : List (IPv4 × ℕ)} :
    IsTopKIPs P k res ↔
      (res.map Prod.fst).Nodup ∧
      (∀ e ∈ res, e.2 = P.count e.1 ∧ 0 < e.2) ∧
      res.length = min k (distinctIPs P).card ∧
      (∀ e ∈ res, ∀ ip' ∈ P, ip' ∉ res.map Prod.fst → P.count ip' ≤ e.2) :=
  Iff.rfl

/-- Top-$k$ frequent IPv4 addresses sorted in descending order of occurrence count. -/
def IsSortedTopKIPs (P : List IPv4) (k : ℕ) (res : List (IPv4 × ℕ)) : Prop :=
  IsTopKIPs P k res ∧ res.Pairwise (fun x y ↦ y.2 ≤ x.2)

/-- Unfolding equality for `IsSortedTopKIPs`. -/
theorem isSortedTopKIPs_def (P : List IPv4) (k : ℕ) (res : List (IPv4 × ℕ)) :
    IsSortedTopKIPs P k res = (IsTopKIPs P k res ∧ res.Pairwise (fun x y ↦ y.2 ≤ x.2)) :=
  rfl

/-- Logical equivalence unfolding `IsSortedTopKIPs`. -/
theorem isSortedTopKIPs_iff {P : List IPv4} {k : ℕ} {res : List (IPv4 × ℕ)} :
    IsSortedTopKIPs P k res ↔ IsTopKIPs P k res ∧ res.Pairwise (fun x y ↦ y.2 ≤ x.2) :=
  Iff.rfl

/-- Any list `pairs` of key-unique positive multiplicity pairs covering every IP in `P` is a
permutation of `ipCountPairs P`. -/
theorem perm_ipCountPairs_of_nodup_fst {P : List IPv4} {pairs : List (IPv4 × ℕ)}
    (hnodup : (pairs.map Prod.fst).Nodup)
    (hmem : ∀ p ∈ pairs, p.2 = P.count p.1 ∧ 0 < p.2)
    (hcov : ∀ ip ∈ P, (ip, P.count ip) ∈ pairs) :
    pairs.Perm (ipCountPairs P) := by
  refine (List.perm_ext_iff_of_nodup (hnodup.of_map Prod.fst) (nodup_ipCountPairs P)).mpr ?_
  intro p
  constructor
  · intro hp
    obtain ⟨hcnt, hpos⟩ := hmem p hp
    exact mem_ipCountPairs_iff.mpr ⟨List.count_pos_iff.mp (hcnt ▸ hpos), hcnt⟩
  · intro hp
    obtain ⟨hip, hcnt⟩ := mem_ipCountPairs_iff.mp hp
    have hcovp := hcov p.1 hip
    rwa [← hcnt] at hcovp

/-- Bridge characterization of `IsTopKIPs P k res` when `res` is a sublist/subset of
`ipCountPairs P`. -/
theorem isTopKIPs_iff_of_subset {P : List IPv4} {k : ℕ} {res : List (IPv4 × ℕ)}
    (hsub : res ⊆ ipCountPairs P) :
    IsTopKIPs P k res ↔
      res.Nodup ∧
      res.length = min k (ipCountPairs P).length ∧
      (∀ e ∈ res, ∀ q ∈ ipCountPairs P, q ∉ res → q.2 ≤ e.2) := by
  have hspec : ∀ e ∈ res, e.2 = P.count e.1 ∧ 0 < e.2 :=
    fun e he ↦ ipCountPairs_mem_spec (hsub he)
  have hnodup_iff : (res.map Prod.fst).Nodup ↔ res.Nodup := by
    constructor
    · exact fun h ↦ h.of_map Prod.fst
    · intro hnd
      rw [List.nodup_map_iff_inj_on hnd]
      intro x hx y hy hxy
      have hx' := (mem_ipCountPairs_iff.mp (hsub hx)).2
      have hy' := (mem_ipCountPairs_iff.mp (hsub hy)).2
      exact Prod.ext hxy (hx'.trans (hxy ▸ hy'.symm))
  have htop_iff :
      (∀ e ∈ res, ∀ ip' ∈ P, ip' ∉ res.map Prod.fst → P.count ip' ≤ e.2) ↔
      (∀ e ∈ res, ∀ q ∈ ipCountPairs P, q ∉ res → q.2 ≤ e.2) := by
    constructor
    · intro h e he q hq hqnot
      obtain ⟨hq1, hq2⟩ := mem_ipCountPairs_iff.mp hq
      have hnotfst : q.1 ∉ res.map Prod.fst := by
        intro hmem
        rw [List.mem_map] at hmem
        obtain ⟨e', he', he1⟩ := hmem
        have he2 := (mem_ipCountPairs_iff.mp (hsub he')).2
        have heq : e' = q := Prod.ext he1 (he2.trans (he1 ▸ hq2.symm))
        exact hqnot (heq ▸ he')
      exact hq2 ▸ h e he q.1 hq1 hnotfst
    · intro h e he ip' hip' hnotfst
      have hqmem : (ip', P.count ip') ∈ ipCountPairs P := mem_ipCountPairs_of_mem hip'
      have hqnot : (ip', P.count ip') ∉ res :=
        fun hmem ↦ hnotfst (List.mem_map.mpr ⟨(ip', P.count ip'), hmem, rfl⟩)
      exact h e he (ip', P.count ip') hqmem hqnot
  rw [isTopKIPs_iff, hnodup_iff, length_ipCountPairs, htop_iff]
  exact ⟨fun ⟨h1, _, h3, h4⟩ ↦ ⟨h1, h3, h4⟩, fun ⟨h1, h3, h4⟩ ↦ ⟨h1, hspec, h3, h4⟩⟩

/-- Bridge characterization of `IsTopKIPs P k res` for any `pairs` that is a permutation of
`ipCountPairs P` with `res ⊆ pairs`. -/
theorem isTopKIPs_iff_of_subset_perm {P : List IPv4} {k : ℕ}
    {pairs res : List (IPv4 × ℕ)} (hperm : pairs.Perm (ipCountPairs P))
    (hsub : res ⊆ pairs) :
    IsTopKIPs P k res ↔
      res.Nodup ∧
      res.length = min k pairs.length ∧
      (∀ e ∈ res, ∀ q ∈ pairs, q ∉ res → q.2 ≤ e.2) := by
  have hsub' : res ⊆ ipCountPairs P := fun _ hx ↦ hperm.mem_iff.mp (hsub hx)
  rw [isTopKIPs_iff_of_subset hsub', hperm.length_eq]
  simp_rw [hperm.mem_iff]

/-- `IsTopKIPs P k` is preserved under permutations of the result list `res`. -/
theorem isTopKIPs_of_perm {P : List IPv4} {k : ℕ} {res₁ res₂ : List (IPv4 × ℕ)}
    (hperm : res₁.Perm res₂) (h : IsTopKIPs P k res₁) : IsTopKIPs P k res₂ := by
  rcases isTopKIPs_iff.mp h with ⟨hnd, hmem, hlen, htop⟩
  refine isTopKIPs_iff.mpr ⟨(hperm.map Prod.fst).nodup_iff.mp hnd, ?_, ?_, ?_⟩
  · intro e he
    exact hmem e (hperm.mem_iff.mpr he)
  · exact hperm.length_eq.symm.trans hlen
  · intro e he ip' hip' hnot
    exact htop e (hperm.mem_iff.mpr he) ip' hip'
      (fun hmem' ↦ hnot ((hperm.map Prod.fst).mem_iff.mp hmem'))

/-- Permutation equivalence on result lists for `IsTopKIPs P k`. -/
theorem isTopKIPs_perm_iff {P : List IPv4} {k : ℕ} {res₁ res₂ : List (IPv4 × ℕ)}
    (hperm : res₁.Perm res₂) : IsTopKIPs P k res₁ ↔ IsTopKIPs P k res₂ :=
  ⟨isTopKIPs_of_perm hperm, isTopKIPs_of_perm hperm.symm⟩

/-- `IsTopKIPs` is preserved under permutations of the input IPv4 stream `P`. -/
theorem isTopKIPs_of_input_perm {P₁ P₂ : List IPv4} {k : ℕ} {res : List (IPv4 × ℕ)}
    (hperm : P₁.Perm P₂) (h : IsTopKIPs P₁ k res) : IsTopKIPs P₂ k res := by
  have hfin : distinctIPs P₁ = distinctIPs P₂ := by
    apply List.toFinset.ext
    intro ip
    exact hperm.mem_iff
  rcases isTopKIPs_iff.mp h with ⟨hnd, hmem, hlen, htop⟩
  refine isTopKIPs_iff.mpr ⟨hnd, ?_, ?_, ?_⟩
  · intro e he
    simpa only [hperm.count_eq] using hmem e he
  · simpa only [hfin] using hlen
  · intro e he ip' hip' hnot
    rw [← hperm.count_eq ip']
    exact htop e he ip' (hperm.mem_iff.mpr hip') hnot

/-- Non-vacuity witness: for every IPv4 stream `P` and target count `k`, there exists a sorted
top-$k$ result satisfying `IsSortedTopKIPs P k`. -/
theorem exists_isSortedTopKIPs (P : List IPv4) (k : ℕ) :
    ∃ res : List (IPv4 × ℕ), IsSortedTopKIPs P k res := by
  let r : IPv4 × ℕ → IPv4 × ℕ → Prop := fun x y ↦ y.2 ≤ x.2
  have : IsTrans (IPv4 × ℕ) r := ⟨fun _ _ _ h₁ h₂ ↦ le_trans h₂ h₁⟩
  have : Std.Total r := ⟨fun x y ↦ le_total y.2 x.2⟩
  let sorted := (ipCountPairs P).insertionSort r
  refine ⟨sorted.take k, ?_, ?_⟩
  · have hperm : sorted.Perm (ipCountPairs P) := List.perm_insertionSort r (ipCountPairs P)
    have hsub : sorted.take k ⊆ sorted := List.take_subset k sorted
    refine (isTopKIPs_iff_of_subset_perm hperm hsub).mpr ⟨?_, ?_, ?_⟩
    · exact ((hperm.nodup_iff).mpr (nodup_ipCountPairs P)).take
    · simp [List.length_take]
    · intro e he q hq hqnot
      have hpw : sorted.Pairwise r := List.pairwise_insertionSort r (ipCountPairs P)
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
      have hi_take : i < min k sorted.length := by simpa [List.length_take] using hi
      have hj_ge : min k sorted.length ≤ j := by
        by_contra hlt
        push Not at hlt
        exact hqnot (List.mem_iff_getElem.mpr ⟨j, by simpa [List.length_take] using hlt,
          by simp⟩)
      have hij : i < j := lt_of_lt_of_le hi_take hj_ge
      have hi_sorted : i < sorted.length := lt_of_lt_of_le hi_take (min_le_right _ _)
      simpa [List.getElem_take] using List.pairwise_iff_getElem.mp hpw i j hi_sorted hj hij
  · exact (List.pairwise_insertionSort r (ipCountPairs P)).take

end FlowAndTopK

section RadixErrata

/-- The base-255 first-layer block index formula $a \cdot 255 \cdot 255 + b \cdot 255$. -/
def tlmbPrintedBlockIdx (a b : Fin 256) : ℕ :=
  a.val * 255 * 255 + b.val * 255

/-- The printed TLMB block index formula collides on distinct octet pairs `(0, 255)` and `(1, 0)`
at index `65025`. -/
theorem tlmbPrintedBlockIdx_collision :
    ((⟨0, by decide⟩, ⟨255, by decide⟩) : Fin 256 × Fin 256) ≠
      (⟨1, by decide⟩, ⟨0, by decide⟩) ∧
    tlmbPrintedBlockIdx ⟨0, by decide⟩ ⟨255, by decide⟩ = 65025 ∧
    tlmbPrintedBlockIdx ⟨1, by decide⟩ ⟨0, by decide⟩ = 65025 := by
  decide

/-- The printed TLMB block index formula is not injective on `Fin 256 × Fin 256`. -/
theorem not_injective_tlmbPrintedBlockIdx :
    ¬ Function.Injective (fun p : Fin 256 × Fin 256 ↦ tlmbPrintedBlockIdx p.1 p.2) := by
  intro hinj
  obtain ⟨hne, h1, h2⟩ := tlmbPrintedBlockIdx_collision
  exact hne (hinj (h1.trans h2.symm))

/-- The printed TLMB block index formula overflows the `256 * 256` Layer-1 block range on
`(1, 3)`. -/
theorem tlmbPrintedBlockIdx_exceeds_layer1 :
    256 * 256 ≤ tlmbPrintedBlockIdx ⟨1, by decide⟩ ⟨3, by decide⟩ := by
  decide

/-- The base-255 shared-block slot index formula $b \cdot 255 \cdot 255 + c \cdot 255 + d$. -/
def ssmbPrintedSlotIdx (b c d : Fin 256) : ℕ :=
  b.val * 255 * 255 + c.val * 255 + d.val

/-- The printed SSMB slot index formula collides on distinct octet triples `(0, 0, 255)` and
`(0, 1, 0)` at index `255`. -/
theorem ssmbPrintedSlotIdx_collision_low :
    ((⟨0, by decide⟩, ⟨0, by decide⟩, ⟨255, by decide⟩) : Fin 256 × Fin 256 × Fin 256) ≠
      (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩) ∧
    ssmbPrintedSlotIdx ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨255, by decide⟩ = 255 ∧
    ssmbPrintedSlotIdx ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ = 255 := by
  decide

/-- The printed SSMB slot index formula collides on distinct octet triples `(0, 255, 0)` and
`(1, 0, 0)` at index `65025`. -/
theorem ssmbPrintedSlotIdx_collision_high :
    ((⟨0, by decide⟩, ⟨255, by decide⟩, ⟨0, by decide⟩) : Fin 256 × Fin 256 × Fin 256) ≠
      (⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩) ∧
    ssmbPrintedSlotIdx ⟨0, by decide⟩ ⟨255, by decide⟩ ⟨0, by decide⟩ = 65025 ∧
    ssmbPrintedSlotIdx ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ = 65025 := by
  decide

/-- The printed SSMB slot index formula is not injective on `Fin 256 × Fin 256 × Fin 256`. -/
theorem not_injective_ssmbPrintedSlotIdx :
    ¬ Function.Injective
      (fun t : Fin 256 × Fin 256 × Fin 256 ↦ ssmbPrintedSlotIdx t.1 t.2.1 t.2.2) := by
  intro hinj
  obtain ⟨hne, h1, h2⟩ := ssmbPrintedSlotIdx_collision_low
  exact hne (hinj (h1.trans h2.symm))

end RadixErrata

end Papers.arxiv_2108_04000
