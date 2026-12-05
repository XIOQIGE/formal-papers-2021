module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Everton R. Lira, Heverton B. de Macêdo,
   Danielli A. Lima, Leonardo Alt, Gina M. B. Oliveira, "A reversible system based on hybrid
   toggle radius-4 cellular automata and its application as a block cipher", arXiv:2106.04777,
   https://arxiv.org/abs/2106.04777, DOI: https://doi.org/10.1007/s11047-023-09941-6. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Encryption.Cipher
public import CslibFrontier.Crypto.Primitives.BlockCipher.Modes
public import CslibFrontier.Probability.Entropy
public import Papers.arxiv_2106_04777.Defs
public import Papers.arxiv_2106_04777.Reversibility
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2106_04777.MooreMachine

/-!
# HCA Block Cipher Algorithms, Key Entropy Filter, and Security Properties

Formalizes Sections 3.1, 3.2, 3.5, and 6 of Lira, de Macêdo, Lima, Alt, and Oliveira
(`arXiv:2106.04777`):

* Algorithm 1 (`\label{alg:cipher}`, `main.tex:420-436`): 128-round HCA encryption (`hcaCipher`),
  applying backward evolution `λ`, 8-bit circular shift in the direction opposite to `K[256]`, and
  1-bit left circular key shift at each round.
* Algorithm 2 (`\label{alg:decipher}`, `main.tex:438-455`): 128-round HCA decryption
  (`hcaDecipher`), initializing `K ← Shift_127(K, left)` and applying 8-bit circular shift in
  direction `K[256]`, forward evolution `Φ`, and 1-bit right circular key shift at each round.
* Exact round-trip invertibility `hcaDecipher K (hcaCipher K s) = s` and
  `hcaCipher K (hcaDecipher K s) = s`, packaging HCA as `Equiv.Perm (BitString 128)` and as a
  correct `Cslib.Crypto.Cipher`, plus multi-block CBC, OFB, CFB, and CTR mode round-trip
  compatibility (Section 3.1, `main.tex:189`).
* Normalized spatial entropy (Equation (1), `main.tex:199-202`) using
  `Cslib.Probability.PMF.entropy`, bounded in `[0, 1]`, with valid key predicate `h > 0.75`,
  discarding constant keys (`h = 0`), and proving existence of valid left- and right-toggle keys
  achieving `h = 1` via the order-8 binary de Bruijn cycle from `MooreMachine`.
* Avalanche difference `Z = Y ⊕ Y'` (Section 6.2, `main.tex:568`) and collision-freeness
  (Section 6.3, `main.tex:595`).

## Main definitions

* `Papers.arxiv_2106_04777.hcaCipherGen`, `hcaDecipherGen`, `hcaCipher`, `hcaDecipher`:
  Algorithms 1 and 2.
* `Papers.arxiv_2106_04777.hcaCipherPerm`: permutation of 128-bit blocks under key `K`.
* `Papers.arxiv_2106_04777.hcaCryptoCipher`: `Cslib.Crypto.Cipher` instance for HCA.
* `Papers.arxiv_2106_04777.normalizedSpatialEntropy`, `keySubstringPMF`, `IsValidHCAKey`:
  Equation (1) entropy and the `h > 0.75` key-validity predicate.
* `Papers.arxiv_2106_04777.avalancheDiff`, `flipBit`: single-bit avalanche operator.

## Main results

* `Papers.arxiv_2106_04777.hcaDecipherGen_hcaCipherGen`, `hcaCipherGen_hcaDecipherGen`:
  exact invertibility of Algorithms 1 and 2 for any radius `r`, block size `N ≥ 2r`, and rounds `T`.
* `Papers.arxiv_2106_04777.hcaDecipher_hcaCipher`, `hcaCipher_hcaDecipher`:
  exact invertibility for 128-bit radius-4 HCA.
* `Papers.arxiv_2106_04777.hcaCryptoCipher_correct`: `Cslib.Crypto.Cipher.Correct`.
* `Papers.arxiv_2106_04777.hca_cbc_roundtrip`, `hca_ofb_roundtrip`, `hca_cfb_roundtrip`,
  `hca_ctr_roundtrip`: mode-of-operation compatibility.
* `Papers.arxiv_2106_04777.normalizedSpatialEntropy_eq_sum`, `normalizedSpatialEntropy_nonneg`,
  `normalizedSpatialEntropy_le_one`, `exists_validHCAKey`, `not_isValidHCAKey_const`.
* `Papers.arxiv_2106_04777.plaintextAvalanche_ne_zero`, `hcaCipher_collisionFree`.
-/

public section

namespace Papers.arxiv_2106_04777

open Cslib Cslib.Crypto Cslib.Probability

/-! ### Algorithms 1 & 2: HCA Cipher and Decipher -/

/-- One encryption round of HCA (lines 2–5 of Algorithm 1,
`main.tex:430-433`): apply backward evolution `λ(s, φ_m, φ_b)` then circularly shift by `2r`
in the direction opposite to `toggle_direction(K[2^(2r)])`. -/
@[expose] def hcaCipherRound {r N : ℕ} [NeZero N] (K : HCAKey r) (s : BitString N) :
    BitString N :=
  shiftDir (2 * r) (keyDirection K).opposite
    (backwardStep (keyDirection K) r (createRuleMain K) (createRuleBorder K) s)

/-- One decryption round of HCA (lines 3–6 of Algorithm 2,
`main.tex:449-452`): circularly shift by `2r` in direction `toggle_direction(K[2^(2r)])`, then
apply forward evolution `Φ(s, φ_m, φ_b)`. -/
@[expose] def hcaDecipherRound {r N : ℕ} [NeZero N] (K : HCAKey r) (s : BitString N) :
    BitString N :=
  forwardStep r (createRuleMain K) (createRuleBorder K)
    (shiftDir (2 * r) (keyDirection K) s)

/-- Single-round decryption inverts single-round encryption. -/
theorem hcaDecipherRound_hcaCipherRound {r N : ℕ} [NeZero N] (hN : 2 * r ≤ N)
    (K : HCAKey r) (s : BitString N) :
    hcaDecipherRound K (hcaCipherRound K s) = s := by
  simp only [hcaDecipherRound, hcaCipherRound, shiftDir_opposite]
  exact forwardStep_backwardStep hN (createRuleMain_isToggle K) (createRuleBorder_isBorderRule K) s

/-- Single-round encryption inverts single-round decryption. -/
theorem hcaCipherRound_hcaDecipherRound {r N : ℕ} [NeZero N] (hN : 2 * r ≤ N)
    (K : HCAKey r) (s : BitString N) :
    hcaCipherRound K (hcaDecipherRound K s) = s := by
  simp only [hcaDecipherRound, hcaCipherRound]
  rw [backwardStep_forwardStep hN (createRuleMain_isToggle K) (createRuleBorder_isBorderRule K),
    shiftDir_opposite_right]

/-- `T`-round encryption loop shifting `K` left by 1 bit after each round (Algorithm 1,
`main.tex:429-435`). -/
@[expose] def hcaCipherLoop {r N : ℕ} [NeZero N] :
    ℕ → HCAKey r → BitString N → BitString N
  | 0, _, s => s
  | n + 1, K, s => hcaCipherLoop n (shiftLeft 1 K) (hcaCipherRound K s)

/-- `T`-round decryption loop shifting `K` right by 1 bit after each round (Algorithm 2,
`main.tex:448-454`). -/
@[expose] def hcaDecipherLoop {r N : ℕ} [NeZero N] :
    ℕ → HCAKey r → BitString N → BitString N
  | 0, _, s => s
  | n + 1, K, s => hcaDecipherLoop n (shiftRight 1 K) (hcaDecipherRound K s)

/-- General `T`-round HCA encryption algorithm. -/
@[expose] def hcaCipherGen {r N : ℕ} [NeZero N] (T : ℕ) (K : HCAKey r) (s : BitString N) :
    BitString N :=
  hcaCipherLoop T K s

/-- General `T`-round HCA decryption algorithm: pre-shifts `K` left by
`T - 1` positions before running `T` forward-evolution rounds with right key shifts. -/
@[expose] def hcaDecipherGen {r N : ℕ} [NeZero N] (T : ℕ) (K : HCAKey r) (s : BitString N) :
    BitString N :=
  hcaDecipherLoop T (shiftLeft (T - 1) K) s

/-- Key schedule alignment (Section 3.5, `main.tex:403, 414`): for every round `j < T`, the key
used at step `j` of encryption (`Shift_j(K, left)`) equals the key used at step `T - 1 - j` of
decryption (`Shift_{T - 1 - j}(Shift_{T - 1}(K, left), right)`). -/
theorem keySchedule_alignment {r : ℕ} {T j : ℕ} (hj : j < T) (K : HCAKey r) :
    shiftRight (T - 1 - j) (shiftLeft (T - 1) K) = shiftLeft j K := by
  rw [shiftRight_shiftLeft_sub (by omega)]
  congr 1; omega

private theorem hcaDecipherLoop_succ_last {r N : ℕ} [NeZero N] :
    ∀ (n : ℕ) (K : HCAKey r) (s : BitString N),
      hcaDecipherLoop (n + 1) K s =
        hcaDecipherRound (shiftRight n K) (hcaDecipherLoop n K s)
  | 0, K, s => by simp [hcaDecipherLoop]
  | n + 1, K, s => by
    change hcaDecipherLoop (n + 1) (shiftRight 1 K) (hcaDecipherRound K s) =
      hcaDecipherRound (shiftRight (n + 1) K)
        (hcaDecipherLoop n (shiftRight 1 K) (hcaDecipherRound K s))
    rw [hcaDecipherLoop_succ_last n (shiftRight 1 K) (hcaDecipherRound K s),
      shiftRight_shiftRight]

private theorem hcaCipherLoop_succ_last {r N : ℕ} [NeZero N] :
    ∀ (n : ℕ) (K : HCAKey r) (s : BitString N),
      hcaCipherLoop (n + 1) K s =
        hcaCipherRound (shiftLeft n K) (hcaCipherLoop n K s)
  | 0, K, s => by simp [hcaCipherLoop]
  | n + 1, K, s => by
    change hcaCipherLoop (n + 1) (shiftLeft 1 K) (hcaCipherRound K s) =
      hcaCipherRound (shiftLeft (n + 1) K)
        (hcaCipherLoop n (shiftLeft 1 K) (hcaCipherRound K s))
    rw [hcaCipherLoop_succ_last n (shiftLeft 1 K) (hcaCipherRound K s),
      shiftLeft_shiftLeft]

/-- **General Invertibility of Algorithms 1 & 2 (`Decipher ∘ Cipher = id`)**: for any radius `r`,
block size `N ≥ 2r`, round count `T`, key `K`, and plaintext `s`, Algorithm 2 exactly recovers `s`
from Algorithm 1's output. -/
theorem hcaDecipherGen_hcaCipherGen {r N : ℕ} [NeZero N] (hN : 2 * r ≤ N)
    (T : ℕ) (K : HCAKey r) (s : BitString N) :
    hcaDecipherGen T K (hcaCipherGen T K s) = s := by
  induction T generalizing K s with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero =>
      simpa [hcaDecipherGen, hcaCipherGen, hcaDecipherLoop, hcaCipherLoop] using
        hcaDecipherRound_hcaCipherRound hN K s
    | succ m =>
      simp only [hcaDecipherGen, hcaCipherGen, Nat.add_sub_cancel]
      rw [hcaDecipherLoop_succ_last (m + 1), shiftRight_shiftLeft, hcaCipherLoop]
      have hshift : shiftLeft (m + 1) K = shiftLeft m (shiftLeft 1 K) := by
        rw [shiftLeft_shiftLeft]
      rw [hshift]
      have hrec := ih (shiftLeft 1 K) (hcaCipherRound K s)
      simp only [hcaDecipherGen, hcaCipherGen, Nat.add_sub_cancel] at hrec
      rw [hrec, hcaDecipherRound_hcaCipherRound hN K s]

/-- **General Invertibility of Algorithms 1 & 2 (`Cipher ∘ Decipher = id`)**: for any radius `r`,
block size `N ≥ 2r`, round count `T`, key `K`, and ciphertext `c`, Algorithm 1 inverts
Algorithm 2. -/
theorem hcaCipherGen_hcaDecipherGen {r N : ℕ} [NeZero N] (hN : 2 * r ≤ N)
    (T : ℕ) (K : HCAKey r) (c : BitString N) :
    hcaCipherGen T K (hcaDecipherGen T K c) = c := by
  induction T generalizing K c with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero =>
      simpa [hcaDecipherGen, hcaCipherGen, hcaDecipherLoop, hcaCipherLoop] using
        hcaCipherRound_hcaDecipherRound hN K c
    | succ m =>
      simp only [hcaDecipherGen, hcaCipherGen, Nat.add_sub_cancel]
      rw [hcaCipherLoop_succ_last (m + 1), hcaDecipherLoop, shiftRight_one_shiftLeft_succ]
      have hrec := ih K (hcaDecipherRound (shiftLeft (m + 1) K) c)
      simp only [hcaDecipherGen, hcaCipherGen, Nat.add_sub_cancel] at hrec
      rw [hrec, hcaCipherRound_hcaDecipherRound hN (shiftLeft (m + 1) K) c]

/-! ### Exact 128-Bit Radius-4 HCA Block Cipher -/

/-- **Algorithm 1** (`\label{alg:cipher}`, `main.tex:420-436`): 128-round HCA encryption mapping
a 257-bit key and 128-bit plaintext block to a 128-bit ciphertext block. -/
@[expose] def hcaCipher (K : BitString 257) (s : BitString 128) : BitString 128 :=
  hcaCipherGen (r := hcaRadius) hcaRounds K s

/-- **Algorithm 2** (`\label{alg:decipher}`, `main.tex:438-455`): 128-round HCA decryption mapping
a 257-bit key and 128-bit ciphertext block back to the 128-bit plaintext block. -/
@[expose] def hcaDecipher (K : BitString 257) (s : BitString 128) : BitString 128 :=
  hcaDecipherGen (r := hcaRadius) hcaRounds K s

/-- Algorithm 2 inverts Algorithm 1 on every 257-bit key and 128-bit block. -/
theorem hcaDecipher_hcaCipher (K : BitString 257) (s : BitString 128) :
    hcaDecipher K (hcaCipher K s) = s :=
  hcaDecipherGen_hcaCipherGen (by decide : 2 * hcaRadius ≤ hcaBlockSize) hcaRounds K s

/-- Algorithm 1 inverts Algorithm 2 on every 257-bit key and 128-bit block. -/
theorem hcaCipher_hcaDecipher (K : BitString 257) (s : BitString 128) :
    hcaCipher K (hcaDecipher K s) = s :=
  hcaCipherGen_hcaDecipherGen (by decide : 2 * hcaRadius ≤ hcaBlockSize) hcaRounds K s

/-- The 128-bit HCA block cipher packaged as an `Equiv.Perm (BitString 128)` for every key `K`. -/
@[expose] def hcaCipherPerm (K : BitString 257) : Equiv.Perm (BitString 128) where
  toFun := hcaCipher K
  invFun := hcaDecipher K
  left_inv := hcaDecipher_hcaCipher K
  right_inv := hcaCipher_hcaDecipher K

/-- HCA encryption is a bijection on 128-bit blocks for every 257-bit key `K` (keeping ciphertext
length equal to plaintext length, `main.tex:152, 176`). -/
theorem hcaCipher_bijective (K : BitString 257) :
    Function.Bijective (hcaCipher K) :=
  (hcaCipherPerm K).bijective

/-! ### `Cslib.Crypto.Cipher` Instantiation and Block Cipher Modes (Section 3.1, `main.tex:189`) -/

/-- HCA packaged as a canonical `Cslib.Crypto.Cipher` on 257-bit keys and 128-bit blocks. -/
@[expose] def hcaCryptoCipher : Cipher (BitString 257) (BitString 128) (BitString 128) where
  encrypt K m := pure (hcaCipher K m)
  decrypt K c := some (hcaDecipher K c)

/-- HCA satisfies `Cslib.Crypto.Cipher.Correct`. -/
theorem hcaCryptoCipher_correct : hcaCryptoCipher.Correct := by
  intro K m c hc
  have hcm : c = hcaCipher K m := by
    simpa [hcaCryptoCipher] using hc
  rw [hcm]
  simp only [hcaCryptoCipher, hcaDecipher_hcaCipher]

/-- Multi-block CBC mode round-trip correctness for HCA (Section 3.1, `main.tex:189`). -/
theorem hca_cbc_roundtrip (K : BitString 257) (iv : BitString 128)
    (ms : List (BitString 128)) :
    cbcDecryptBlocks (hcaDecipher K) iv (cbcEncryptBlocks (hcaCipher K) iv ms) = ms :=
  cbcDecryptBlocks_cbcEncryptBlocks (hcaDecipher_hcaCipher K) iv ms

/-- Multi-block OFB mode round-trip correctness for HCA (Section 3.1, `main.tex:189`). -/
theorem hca_ofb_roundtrip (K : BitString 257) (iv : BitString 128)
    (ms : List (BitString 128)) :
    ofbDecryptBlocks (hcaCipher K) iv (ofbEncryptBlocks (hcaCipher K) iv ms) = ms :=
  ofbDecryptBlocks_ofbEncryptBlocks (hcaCipher K) iv ms

/-- Multi-block CFB mode round-trip correctness for HCA (Section 3.1, `main.tex:189`). -/
theorem hca_cfb_roundtrip (K : BitString 257) (iv : BitString 128)
    (ms : List (BitString 128)) :
    cfbDecryptBlocks (hcaCipher K) iv (cfbEncryptBlocks (hcaCipher K) iv ms) = ms :=
  cfbDecryptBlocks_cfbEncryptBlocks (hcaCipher K) iv ms

/-- Multi-block CTR mode round-trip correctness for HCA (Section 3.1, `main.tex:189`). -/
theorem hca_ctr_roundtrip (K : BitString 257)
    (counter : BitString 128 → ℕ → BitString 128) (iv : BitString 128)
    (ms : List (BitString 128)) :
    ctrDecryptBlocks (hcaCipher K) counter iv
      (ctrEncryptBlocks (hcaCipher K) counter iv ms) = ms :=
  ctrDecryptBlocks_ctrEncryptBlocks (hcaCipher K) counter iv ms

/-! ### Normalized Spatial Entropy and Valid Keys (Section 3.2 Eq. 1, Section 6.1) -/

/-- Normalized spatial entropy `h(p) = (-∑_{i} p_i log₂(p_i)) / 8` on 8-bit substring
distributions (Equation (1), `main.tex:199-202`), expressed directly via
`Cslib.Probability.PMF.entropy`. -/
@[expose] noncomputable def normalizedSpatialEntropy (p : PMF (BitString 8)) : ℝ :=
  PMF.entropy p / 8

/-- Exact agreement with Equation (1) (`\label{eq_1}`, `main.tex:201`). -/
theorem normalizedSpatialEntropy_eq_sum (p : PMF (BitString 8)) :
    normalizedSpatialEntropy p =
      (-(∑ x : BitString 8, (p x).toReal * Real.logb 2 (p x).toReal)) / 8 := by
  rw [normalizedSpatialEntropy, PMF.entropy_eq_sum_surprisal]
  simp only [PMF.surprisal, mul_neg, Finset.sum_neg_distrib]

/-- Normalized spatial entropy is nonnegative (`0 ≤ h(p)`). -/
theorem normalizedSpatialEntropy_nonneg (p : PMF (BitString 8)) :
    0 ≤ normalizedSpatialEntropy p :=
  div_nonneg (PMF.entropy_nonneg p) (by norm_num)

/-- Normalized spatial entropy is bounded above by `1` (`h(p) ≤ 1`, Section 6.1, `main.tex:558`). -/
theorem normalizedSpatialEntropy_le_one (p : PMF (BitString 8)) :
    normalizedSpatialEntropy p ≤ 1 := by
  have hle : PMF.entropy p ≤ Real.logb 2 (Fintype.card (BitString 8)) := PMF.entropy_le_log_card p
  have hlog : Real.logb 2 (Fintype.card (BitString 8) : ℝ) = 8 := by
    rw [BitString.card, show ((2 ^ 8 : ℕ) : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    norm_num
  rw [hlog] at hle
  rw [normalizedSpatialEntropy]
  linarith

/-- Uniform distribution over 8-bit substrings achieves maximal normalized spatial entropy `1`. -/
theorem normalizedSpatialEntropy_uniform :
    normalizedSpatialEntropy (PMF.uniformOfFintype (BitString 8)) = 1 := by
  rw [normalizedSpatialEntropy, PMF.entropy_uniform, BitString.card,
    show ((2 ^ 8 : ℕ) : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  norm_num

/-- The 8-bit cyclic sliding window starting at position `i` in a 256-bit key seed `k`. -/
@[expose] def keySubstringWindow (k : BitString 256) (i : Fin 256) : BitString 8 :=
  fun j => k (modIdx ((i : ℤ) + (j : ℤ)))

/-- Empirical distribution of the 256 cyclic 8-bit substrings of the initial 256 bits of a key
(Section 3.2, `main.tex:197-202`). -/
@[expose] noncomputable def keySubstringPMF (k : BitString 256) : PMF (BitString 8) :=
  (PMF.uniformOfFintype (Fin 256)).map (keySubstringWindow k)

/-- Validity predicate for a 257-bit HCA cryptographic key: normalized spatial entropy on its
initial 256 bits strictly exceeds `0.75` (`h > 0.75`, Section 3.2, `main.tex:197, 206`). -/
def IsValidHCAKey (K : BitString 257) : Prop :=
  (3 / 4 : ℝ) < normalizedSpatialEntropy (keySubstringPMF (keyRuleBits (r := hcaRadius) K))

/-- Constant keys (`00⋯0` or `11⋯1` on the initial 256 bits) have spatial entropy `0` and are
discarded (`main.tex:206, 222`). -/
theorem not_isValidHCAKey_const (b dir : Bool) :
    ¬ IsValidHCAKey (Fin.snoc (fun _ : Fin 256 => b) dir) := by
  have hk : keyRuleBits (r := hcaRadius)
      (Fin.snoc (α := fun _ => Bool) (fun _ : Fin 256 => b) dir) = fun _ => b :=
    keyRuleBits_snoc (r := hcaRadius) (fun _ : Fin 256 => b) dir
  have hwin : keySubstringWindow (keyRuleBits (r := hcaRadius)
      (Fin.snoc (fun _ : Fin 256 => b) dir)) = Function.const (Fin 256) (fun _ => b) := by
    rw [hk]
    funext i j
    rfl
  have hpmf : keySubstringPMF (keyRuleBits (r := hcaRadius)
      (Fin.snoc (fun _ : Fin 256 => b) dir)) = PMF.pure (fun _ => b) := by
    rw [keySubstringPMF, hwin, PMF.map_const]
  rw [IsValidHCAKey, hpmf, normalizedSpatialEntropy, PMF.entropy_pure]
  norm_num

private theorem deBruijn_cycle_coord {m : ℕ} {c : Fin (2 ^ (m + 1)) → BitString (m + 1)}
    (hc : IsDirectedHamiltonianCycle (deBruijnDigraph (m + 1)) c) :
    ∀ (j : Fin (m + 1)) (u : Fin (2 ^ (m + 1))),
      c u j = c (modIdx ((u : ℤ) - (j : ℤ))) 0 := by
  intro j
  refine Fin.induction ?_ ?_ j
  · intro u
    simp
  · intro j' ih u
    have hstep := hc.adj (modIdx ((u : ℤ) - 1))
    have hnext : modIdx (N := 2 ^ (m + 1))
        (((modIdx (N := 2 ^ (m + 1)) ((u : ℤ) - 1) : Fin (2 ^ (m + 1))) : ℤ) + 1) = u := by
      rw [modIdx_add_left, sub_add_cancel, modIdx_coe]
    rw [hnext] at hstep
    have hcoord := congrFun hstep j'
    change c (modIdx ((u : ℤ) - 1)) j'.castSucc = c u j'.succ at hcoord
    rw [← hcoord, ih (modIdx ((u : ℤ) - 1)), modIdx_sub_left]
    congr 1
    rw [modIdx_eq_iff, Fin.val_succ, Fin.val_castSucc]
    push_cast
    ring_nf

/-- Non-vacuity of `IsValidHCAKey` for both toggle directions: via the order-8 binary de Bruijn
Hamiltonian cycle from `MooreMachine`, there exist valid left-toggle and right-toggle 257-bit HCA
keys achieving maximal normalized spatial entropy `h = 1 > 0.75`. -/
theorem exists_validHCAKey (d : ToggleDirection) :
    ∃ K : BitString 257, keyDirection (r := hcaRadius) K = d ∧ IsValidHCAKey K := by
  obtain ⟨c, hc, _⟩ := deBruijnDigraph_exists_hamiltonianCycle 7
  let k : BitString 256 := fun i => c (modIdx (-(i : ℤ))) 0
  let K : BitString 257 := Fin.snoc k d.toBool
  have hdir : keyDirection (r := hcaRadius) K = d := by
    rw [keyDirection_snoc (r := hcaRadius) k d.toBool, ToggleDirection.ofBool_toBool]
  have hk : keyRuleBits (r := hcaRadius) K = k :=
    keyRuleBits_snoc (r := hcaRadius) k d.toBool
  have hwin : keySubstringWindow k = fun i : Fin 256 => c (modIdx (-(i : ℤ))) := by
    funext i j
    simp only [keySubstringWindow, k]
    rw [deBruijn_cycle_coord hc j (modIdx (-(i : ℤ))), modIdx_sub_left]
    congr 1
    rw [show -((modIdx (N := 256) ((i : ℤ) + (j : ℤ)) : Fin 256) : ℤ) =
        0 - ((modIdx (N := 256) ((i : ℤ) + (j : ℤ)) : Fin 256) : ℤ) by ring,
      modIdx_sub_right, modIdx_eq_iff]
    ring_nf
  have hneg_bij : Function.Bijective (fun i : Fin 256 => modIdx (N := 256) (-(i : ℤ))) := by
    refine Function.Involutive.bijective fun i => ?_
    rw [show -((modIdx (N := 256) (-(i : ℤ)) : Fin 256) : ℤ) =
        0 - ((modIdx (N := 256) (-(i : ℤ)) : Fin 256) : ℤ) by ring,
      modIdx_sub_right, show (0 : ℤ) - -(i : ℤ) = (i : ℤ) by ring, modIdx_coe]
  have hwin_bij : Function.Bijective (keySubstringWindow k) := by
    rw [hwin]
    exact hc.bijective.comp hneg_bij
  have hpmf : keySubstringPMF k = PMF.uniformOfFintype (BitString 8) := by
    ext x
    rw [keySubstringPMF, PMF.map_apply]
    obtain ⟨i₀, hi₀⟩ := hwin_bij.surjective x
    rw [tsum_eq_single i₀]
    · simp only [hi₀, ↓reduceIte, PMF.uniformOfFintype_apply, Fintype.card_fin, BitString.card]
      norm_num
    · intro i hi
      have hne : x ≠ keySubstringWindow k i := fun h =>
        hi (hwin_bij.injective (h.symm.trans hi₀.symm))
      simp [hne]
  refine ⟨K, hdir, ?_⟩
  rw [IsValidHCAKey, hk, hpmf, normalizedSpatialEntropy_uniform]
  norm_num

/-! ### Security Properties: Avalanche Difference and Collision-Freeness (Section 6) -/

/-- Flip a single bit at position `idx` in an `N`-bit string (Section 6.2, `main.tex:565-566`). -/
@[expose] def flipBit {N : ℕ} (x : BitString N) (idx : Fin N) : BitString N :=
  Function.update x idx (!x idx)

theorem flipBit_ne {N : ℕ} (x : BitString N) (idx : Fin N) :
    flipBit x idx ≠ x := by
  intro h
  have hi := congrFun h idx
  simp only [flipBit, Function.update_self] at hi
  cases hx : x idx <;> simp [hx] at hi

/-- Binary XOR avalanche difference `Z = Y ⊕ Y'` of two 128-bit ciphertexts (Section 6.2,
`main.tex:568`), using `BooleanRing` addition (`+`) on `BitString 128`. -/
@[expose] def avalancheDiff (y y' : BitString 128) : BitString 128 :=
  y + y'

/-- Plaintext avalanche non-degeneracy (Section 6.2, `main.tex:565-568`): flipping any single bit
of a 128-bit plaintext under any key `K` strictly changes the ciphertext (`Z = Y ⊕ Y' ≠ 0`). -/
theorem plaintextAvalanche_ne_zero (K : BitString 257) (x : BitString 128) (idx : Fin 128) :
    avalancheDiff (hcaCipher K x) (hcaCipher K (flipBit x idx)) ≠ 0 := by
  intro hzero
  have heq : hcaCipher K x = hcaCipher K (flipBit x idx) := by
    have hadd := congrArg (fun z => hcaCipher K x + z) hzero
    simp only [avalancheDiff, BitString.add_cancel_left, add_zero] at hadd
    exact hadd.symm
  exact flipBit_ne x idx ((hcaCipher_bijective K).injective heq).symm

/-- Collision-freeness of HCA for any fixed key `K` (Section 6.3, `main.tex:595`): because HCA is
a permutation on 128-bit blocks, distinct plaintexts never collide. -/
theorem hcaCipher_collisionFree (K : BitString 257) {x y : BitString 128}
    (h : hcaCipher K x = hcaCipher K y) : x = y :=
  (hcaCipher_bijective K).injective h

end Papers.arxiv_2106_04777
