module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinmei Huang, Qin Yue, Yansheng Wu,
   Xiaoping Shi, "Ternary primitive LCD BCH codes", arXiv:2104.04193 (v1),
   https://arxiv.org/abs/2104.04193. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_04193.AbsoluteCosetLeaders

/-!
# Cyclic Ternary Words and Forbidden-Pattern Machinery

This module develops the $3$-adic cyclic word representation, complement-shift operations, next
occurrence step decomposition, and forbidden-pattern predicates for cyclic ternary representations
of residues modulo $n = 3^m - 1$, shared between the $m \equiv 0 \pmod 4$ and
$m \equiv 2 \pmod 4$ third-largest absolute coset leader proofs in Section 3 (``) of
Huang, Yue, Wu, and Shi, *Ternary primitive LCD BCH codes* (`arXiv:2104.04193v1`).

## Main declarations

- `Papers.arxiv_2104_04193.evalWord`, `Papers.arxiv_2104_04193.shiftWord`,
  `Papers.arxiv_2104_04193.compWord`, `Papers.arxiv_2104_04193.wordOfNat`,
  `Papers.arxiv_2104_04193.wordOfZMod`:
  MSB-first length-$m$ ternary digit representations of integers modulo $n = 3^m - 1$, together
  with cyclic shifts and digitwise complement $d \mapsto 2 - d$.
- `Papers.arxiv_2104_04193.nextStep`, `Papers.arxiv_2104_04193.nextOcc`,
  `Papers.arxiv_2104_04193.sum_nextStep_eq`:
  next-occurrence step length along $\mathbb{Z}/m\mathbb{Z}$ and its partition identity
  $\sum_{x : P x} \mathrm{nextStep}(x) = m$.
- `Papers.arxiv_2104_04193.ForbiddenWordProps`, `Papers.arxiv_2104_04193.AbsLeaderGe`,
  `Papers.arxiv_2104_04193.forbiddenWordProps_of_prefix`,
  `Papers.arxiv_2104_04193.exists_one_of_forbiddenWordProps`:
  the forbidden subword constraints satisfied whenever all shifts and complement-shifts are at
  least $\delta$ and $\delta$ begins with $(0, 1, 2)$, together with existence of digit $1$ outside
  $C_{\delta_2}$ for even $m \ge 2$.

## Source correspondence

- `Ternary_LCD_AMC.tex`:
  - Section 3 (lines 241–246, 385–406, 424–440): $3$-adic cyclic expansion and forbidden-block
    reductions used in Theorem 3.3 (``).

## Formalization Notes

- None for this shared cyclic-word layer.
-/

public section

open scoped Finset

namespace Papers.arxiv_2104_04193

section CyclicTernaryWords

/-- MSB-first integer evaluation $\sum_{i=0}^{m-1} w(i) 3^{m-1-i}$ of a cyclic ternary word
$w : \mathbb{Z}/m\mathbb{Z} \to \mathrm{Fin}\,3$. -/
def evalWord {m : ℕ} (w : ZMod m → Fin 3) : ℕ :=
  ∑ i : Fin m, (w (i : ZMod m)).val * 3 ^ (m - 1 - i.val)

/-- Cyclic shift $i \mapsto w(i + k)$ of a length-$m$ ternary word. -/
@[expose] def shiftWord {m : ℕ} (k : ZMod m) (w : ZMod m → Fin 3) : ZMod m → Fin 3 :=
  fun i ↦ w (i + k)

/-- Pointwise evaluation of `shiftWord`. -/
@[simp] lemma shiftWord_apply {m : ℕ} (k : ZMod m) (w : ZMod m → Fin 3) (i : ZMod m) :
    shiftWord k w i = w (i + k) := rfl

/-- Digitwise ternary complement $i \mapsto 2 - w(i)$ corresponding to negation modulo
$3^m - 1$. -/
@[expose] def compWord {m : ℕ} (w : ZMod m → Fin 3) : ZMod m → Fin 3 :=
  fun i ↦ ⟨2 - (w i).val, by have := (w i).isLt; omega⟩

/-- Pointwise `.val` evaluation of `compWord`. -/
lemma compWord_apply_val {m : ℕ} (w : ZMod m → Fin 3) (i : ZMod m) :
    (compWord w i).val = 2 - (w i).val := rfl

/-- Complement of digit `2` is `0`. -/
lemma compWord_apply_eq_zero {m : ℕ} {w : ZMod m → Fin 3} {i : ZMod m} (h : w i = 2) :
    compWord w i = 0 := by rw [Fin.ext_iff, compWord_apply_val, h]; rfl

/-- Complement of digit `1` is `1`. -/
lemma compWord_apply_eq_one {m : ℕ} {w : ZMod m → Fin 3} {i : ZMod m} (h : w i = 1) :
    compWord w i = 1 := by rw [Fin.ext_iff, compWord_apply_val, h]; rfl

/-- Complement of digit `0` is `2`. -/
lemma compWord_apply_eq_two {m : ℕ} {w : ZMod m → Fin 3} {i : ZMod m} (h : w i = 0) :
    compWord w i = 2 := by rw [Fin.ext_iff, compWord_apply_val, h]; rfl

/-- Characterization of `compWord w i = 0`. -/
@[simp] lemma compWord_eq_zero_iff {m : ℕ} {w : ZMod m → Fin 3} {i : ZMod m} :
    compWord w i = 0 ↔ w i = 2 := by
  have := (w i).isLt
  rw [Fin.ext_iff, Fin.ext_iff, compWord_apply_val]; change 2 - (w i).val = 0 ↔ (w i).val = 2
  omega

/-- Characterization of `compWord w i = 1`. -/
@[simp] lemma compWord_eq_one_iff {m : ℕ} {w : ZMod m → Fin 3} {i : ZMod m} :
    compWord w i = 1 ↔ w i = 1 := by
  have := (w i).isLt
  rw [Fin.ext_iff, Fin.ext_iff, compWord_apply_val]; change 2 - (w i).val = 1 ↔ (w i).val = 1
  omega

/-- Characterization of `compWord w i = 2`. -/
@[simp] lemma compWord_eq_two_iff {m : ℕ} {w : ZMod m → Fin 3} {i : ZMod m} :
    compWord w i = 2 ↔ w i = 0 := by
  have := (w i).isLt
  rw [Fin.ext_iff, Fin.ext_iff, compWord_apply_val]; change 2 - (w i).val = 2 ↔ (w i).val = 0
  omega

/-- `compWord` is an involution. -/
@[simp] lemma compWord_compWord {m : ℕ} (w : ZMod m → Fin 3) : compWord (compWord w) = w := by
  ext i; have := (w i).isLt; change 2 - (2 - (w i).val) = (w i).val; omega

/-- Composition of cyclic shifts adds the shift amounts. -/
lemma shiftWord_add {m : ℕ} (k₁ k₂ : ZMod m) (w : ZMod m → Fin 3) :
    shiftWord k₁ (shiftWord k₂ w) = shiftWord (k₁ + k₂) w := by
  ext i; simp [shiftWord, add_assoc]

private lemma sum_two_mul_three_pow (m : ℕ) :
    ∑ i : Fin m, 2 * 3 ^ (m - 1 - i.val) = ternaryLen m := by
  rw [ternaryLen_def]
  have hrev : ∀ k : ℕ, ∑ i : Fin k, 2 * 3 ^ (k - 1 - i.val) = ∑ i : Fin k, 2 * 3 ^ i.val :=
    fun k ↦ Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ by
      simp only [Fin.revPerm_apply, Fin.val_rev]; congr 2; omega
  rw [hrev m]
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last]
    simp only [Fin.val_castSucc]
    rw [ih, pow_succ]
    have hpos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
    omega

/-- A ternary word and its complement sum to $3^m - 1$ under `evalWord`. -/
theorem evalWord_add_compWord {m : ℕ} (w : ZMod m → Fin 3) :
    evalWord w + evalWord (compWord w) = ternaryLen m := by
  rw [← sum_two_mul_three_pow m]
  dsimp [evalWord]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (w (i : ZMod m)).val ≤ 2 := by have := (w (i : ZMod m)).isLt; omega
  rw [compWord_apply_val, ← add_mul,
    show (w (i : ZMod m)).val + (2 - (w (i : ZMod m)).val) = 2 by omega]

private lemma evalWord_lt_ternaryLen_of_exists_ne_two {m : ℕ} (hm : 0 < m) (w : ZMod m → Fin 3)
    (hne : ∃ i : ZMod m, w i ≠ 2) : evalWord w < ternaryLen m := by
  cases m with
  | zero => exact absurd hm (Nat.lt_irrefl 0)
  | succ k =>
    rcases hne with ⟨i₀, hi₀⟩
    let f₀ : Fin (k + 1) := ⟨i₀.val, i₀.val_lt⟩
    have hf₀ : ((f₀.val : ℕ) : ZMod (k + 1)) = i₀ := ZMod.natCast_zmod_val i₀
    have hterm : 0 < (compWord w (f₀.val : ZMod (k + 1))).val * 3 ^ (k + 1 - 1 - f₀.val) := by
      rw [hf₀, compWord_apply_val]
      have hlt3 := (w i₀).isLt
      have hne2 : (w i₀).val ≠ 2 := fun h ↦ hi₀ (Fin.ext h)
      exact Nat.mul_pos (by omega) (by positivity)
    have hle := Finset.single_le_sum (f := fun i : Fin (k + 1) ↦
      (compWord w (i.val : ZMod (k + 1))).val * 3 ^ (k + 1 - 1 - i.val))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ f₀)
    have hsum := evalWord_add_compWord w
    change (compWord w (f₀.val : ZMod (k + 1))).val * 3 ^ (k + 1 - 1 - f₀.val) ≤
      evalWord (compWord w) at hle
    omega

/-- Multiplication by $3$ shifts a cyclic ternary word by one position modulo $3^m - 1$. -/
theorem three_mul_evalWord {m : ℕ} (hm : 0 < m) (w : ZMod m → Fin 3) :
    3 * evalWord w = evalWord (shiftWord 1 w) + (w 0).val * ternaryLen m := by
  cases m with
  | zero => exact absurd hm (Nat.lt_irrefl 0)
  | succ k =>
    dsimp [evalWord, shiftWord]
    rw [Finset.mul_sum, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last,
      Nat.cast_zero]
    have hhead : 3 * ((w 0).val * 3 ^ k) =
        (w ((k : ZMod (k + 1)) + 1)).val * 3 ^ (k - k) + (w 0).val * ternaryLen (k + 1) := by
      have hk1 : ((k : ZMod (k + 1)) + 1) = 0 := by
        have hcast : ((k + 1 : ℕ) : ZMod (k + 1)) = 0 := ZMod.natCast_self (k + 1)
        rwa [Nat.cast_add, Nat.cast_one] at hcast
      rw [hk1, Nat.sub_self, pow_zero, mul_one, ternaryLen_def]
      have hpow : 1 ≤ 3 ^ (k + 1) := Nat.one_le_pow (k + 1) 3 (by decide)
      have hpow_succ : 3 * ((w 0).val * 3 ^ k) = (w 0).val * 3 ^ (k + 1) := by rw [pow_succ]; ring
      rw [hpow_succ, Nat.mul_sub_left_distrib, mul_one]
      have hle : (w 0).val ≤ (w 0).val * 3 ^ (k + 1) := Nat.le_mul_of_pos_right _ hpow
      omega
    have htail :
        (∑ i : Fin k, 3 * ((w ((i.val + 1 : ℕ) : ZMod (k + 1))).val * 3 ^ (k - (i.val + 1)))) =
          ∑ i : Fin k, (w ((i : ZMod (k + 1)) + 1)).val * 3 ^ (k - i.val) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : i.val < k := i.isLt
      have hexp : 3 * 3 ^ (k - (i.val + 1)) = 3 ^ (k - i.val) := by
        rw [show k - i.val = (k - (i.val + 1)) + 1 by omega, pow_succ']
      rw [show ((i.val + 1 : ℕ) : ZMod (k + 1)) = (i : ZMod (k + 1)) + 1 by simp]
      calc 3 * ((w ((i : ZMod (k + 1)) + 1)).val * 3 ^ (k - (i.val + 1)))
          = (w ((i : ZMod (k + 1)) + 1)).val * (3 * 3 ^ (k - (i.val + 1))) := by ring
        _ = (w ((i : ZMod (k + 1)) + 1)).val * 3 ^ (k - i.val) := by rw [hexp]
    rw [hhead, htail]; ring

/-- Modular compatibility of `evalWord` with cyclic shifts. -/
theorem natCast_evalWord_shiftWord {m : ℕ} (hm : 0 < m) (w : ZMod m → Fin 3) (t : ℕ) :
    (evalWord (shiftWord (t : ZMod m) w) : ZMod (ternaryLen m)) =
      (evalWord w : ZMod (ternaryLen m)) * (3 : ZMod (ternaryLen m)) ^ t := by
  induction t with
  | zero =>
    have hz : shiftWord ((0 : ℕ) : ZMod m) w = w := by ext i; simp [shiftWord]
    rw [hz, pow_zero, mul_one]
  | succ t ih =>
    have h1 := three_mul_evalWord hm (shiftWord (t : ZMod m) w)
    have hshift : shiftWord 1 (shiftWord (t : ZMod m) w) = shiftWord ((t + 1 : ℕ) : ZMod m) w := by
      rw [shiftWord_add, add_comm 1 (t : ZMod m), Nat.cast_add, Nat.cast_one]
    rw [hshift] at h1
    have hcast := congrArg (Nat.cast (R := ZMod (ternaryLen m))) h1
    push_cast at hcast
    rw [ZMod.natCast_self, mul_zero, add_zero, ih] at hcast
    rw [Nat.cast_add, Nat.cast_one, ← hcast, pow_succ]; ring

/-- Modular compatibility of `evalWord` with complementation. -/
theorem natCast_evalWord_compWord {m : ℕ} (w : ZMod m → Fin 3) :
    (evalWord (compWord w) : ZMod (ternaryLen m)) = -(evalWord w : ZMod (ternaryLen m)) := by
  rw [eq_neg_iff_add_eq_zero]
  have h := congrArg (Nat.cast (R := ZMod (ternaryLen m))) (evalWord_add_compWord w)
  push_cast at h; rwa [ZMod.natCast_self, add_comm] at h

/-- MSB-first $m$-digit ternary expansion of a natural number $x < 3^m$. -/
def wordOfNat (m x : ℕ) : ZMod m → Fin 3 :=
  fun i ↦ ⟨(x / 3 ^ (m - 1 - i.val)) % 3, Nat.mod_lt _ (by decide)⟩

private lemma evalWord_wordOfNat {m x : ℕ} (hx : x < 3 ^ m) : evalWord (wordOfNat m x) = x := by
  induction m generalizing x with
  | zero =>
    simp only [pow_zero] at hx; obtain rfl : x = 0 := by omega
    simp [evalWord]
  | succ k ih =>
    have hxk : x / 3 < 3 ^ k := by rw [pow_succ'] at hx; omega
    have hk_ih := ih hxk
    dsimp [evalWord, wordOfNat] at hk_ih ⊢
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hlast : (k : ZMod (k + 1)).val = k := ZMod.val_natCast_of_lt (Nat.lt_succ_self k)
    have hbody :
        (∑ i : Fin k, (x / 3 ^ (k - (i : ZMod (k + 1)).val)) % 3 * 3 ^ (k - i.val)) =
          3 * (∑ i : Fin k, ((x / 3) / 3 ^ (k - 1 - (i : ZMod k).val)) % 3 *
            3 ^ (k - 1 - i.val)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi_lt : i.val < k := i.isLt
      rw [ZMod.val_natCast_of_lt (lt_trans hi_lt (Nat.lt_succ_self k)),
        ZMod.val_natCast_of_lt hi_lt, show k - i.val = (k - 1 - i.val) + 1 by omega, pow_succ',
        Nat.div_div_eq_div_mul, mul_comm 3 (3 ^ (k - 1 - i.val)), ← Nat.div_div_eq_div_mul]
      ring
    have htail_k : x / 3 ^ (k - (k : ZMod (k + 1)).val) % 3 * 3 ^ (k - k) = x % 3 := by
      rw [hlast, Nat.sub_self, pow_zero, Nat.div_one, mul_one]
    change (∑ x_1 : Fin k, x / 3 ^ (k - (x_1.val : ZMod (k + 1)).val) % 3 * 3 ^ (k - x_1.val)) +
        x / 3 ^ (k - (k : ZMod (k + 1)).val) % 3 * 3 ^ (k - k) = x
    rw [hbody, hk_ih, htail_k]; omega

/-- Cyclic $m$-digit ternary expansion of a residue $s \in \mathbb{Z}/(3^m - 1)\mathbb{Z}$. -/
def wordOfZMod {m : ℕ} (s : ZMod (ternaryLen m)) : ZMod m → Fin 3 := wordOfNat m s.val

/-- Evaluating `wordOfZMod s` recovers `s.val`. -/
@[simp] theorem evalWord_wordOfZMod {m : ℕ} (hm : 0 < m) (s : ZMod (ternaryLen m)) :
    evalWord (wordOfZMod s) = s.val := by
  have _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  have hlt : s.val < 3 ^ m := by have := s.val_lt; have := ternaryLen_add_one m; omega
  exact evalWord_wordOfNat hlt

private lemma exists_ne_two_wordOfZMod {m : ℕ} (hm : 0 < m) (s : ZMod (ternaryLen m)) :
    ∃ i : ZMod m, wordOfZMod s i ≠ 2 := by
  have _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  by_contra h; push Not at h
  have hcomp : evalWord (compWord (wordOfZMod s)) = 0 := by
    dsimp [evalWord]; exact Finset.sum_eq_zero fun i _ ↦ by rw [compWord_apply_val, h _]; simp
  have hadd := evalWord_add_compWord (wordOfZMod s)
  rw [evalWord_wordOfZMod hm s] at hadd
  exact (s.val_lt).ne (by omega)

private def evalFin : ∀ m : ℕ, (Fin m → Fin 3) → ℕ
  | 0, _ => 0
  | k + 1, f => (f 0).val * 3 ^ k + evalFin k (fun i ↦ f i.succ)

private lemma evalFin_eq_sum :
    ∀ {m : ℕ} (f : Fin m → Fin 3), evalFin m f = ∑ i : Fin m, (f i).val * 3 ^ (m - 1 - i.val)
  | 0, _ => by simp [evalFin]
  | k + 1, f => by
    rw [evalFin, evalFin_eq_sum (fun i ↦ f i.succ), Fin.sum_univ_succ]
    simp [Nat.sub_sub, add_comm]

private lemma evalFin_lt_three_pow : ∀ {m : ℕ} (f : Fin m → Fin 3), evalFin m f < 3 ^ m
  | 0, _ => by simp [evalFin]
  | k + 1, f => by
    have hf0 : (f 0).val ≤ 2 := by have := (f 0).isLt; omega
    have htail := evalFin_lt_three_pow (fun i ↦ f i.succ)
    have hmul : (f 0).val * 3 ^ k ≤ 2 * 3 ^ k := Nat.mul_le_mul_right _ hf0
    rw [evalFin, pow_succ']; omega

private lemma evalFin_lt_of_prefix :
    ∀ {m : ℕ} (u v : Fin m → Fin 3) {j : ℕ} (hj : j < m),
      (∀ i : Fin m, i.val < j → u i = v i) → u ⟨j, hj⟩ < v ⟨j, hj⟩ → evalFin m u < evalFin m v
  | 0, _, _, j, hj, _, _ => absurd hj (Nat.not_lt_zero j)
  | k + 1, u, v, 0, _, _, hlt => by
    have hu_tail := evalFin_lt_three_pow (fun i ↦ u i.succ)
    have hmul : ((u 0).val + 1) * 3 ^ k ≤ (v 0).val * 3 ^ k := Nat.mul_le_mul_right _ hlt
    rw [add_mul, one_mul] at hmul; rw [evalFin, evalFin]; omega
  | k + 1, u, v, j + 1, hj, hpref, hlt => by
    have h0 : u 0 = v 0 := hpref 0 (Nat.zero_lt_succ j)
    have htail := evalFin_lt_of_prefix (fun i ↦ u i.succ) (fun i ↦ v i.succ) (by omega : j < k)
      (fun i hi ↦ hpref i.succ (Nat.succ_lt_succ hi)) hlt
    rw [evalFin, evalFin, h0]; omega

/-- Lexicographic prefix strict inequality on `evalWord`. -/
theorem evalWord_lt_of_prefix {m : ℕ} (u v : ZMod m → Fin 3) {k : ℕ} (hk : k < m)
    (hpref : ∀ j : ℕ, j < k → u (j : ZMod m) = v (j : ZMod m))
    (hlt : u (k : ZMod m) < v (k : ZMod m)) : evalWord u < evalWord v := by
  have hcast : ∀ w : ZMod m → Fin 3,
      evalWord w = evalFin m (fun i : Fin m ↦ w (i.val : ZMod m)) := fun w ↦ by
    rw [evalFin_eq_sum]; rfl
  rw [hcast u, hcast v]
  exact evalFin_lt_of_prefix _ _ hk (fun i hi ↦ hpref i.val hi) hlt

/-- `evalWord` is injective on `ZMod m → Fin 3` for $m > 0$. -/
theorem evalWord_injective {m : ℕ} (hm : 0 < m) : Function.Injective (evalWord (m := m)) := by
  have _ : NeZero m := ⟨hm.ne'⟩
  intro u v huv
  by_contra hne
  have hex : ∃ k : ℕ, k < m ∧ u (k : ZMod m) ≠ v (k : ZMod m) := by
    rcases Function.ne_iff.mp hne with ⟨i, hi⟩
    exact ⟨i.val, i.val_lt, by simpa [ZMod.natCast_zmod_val] using hi⟩
  let k := Nat.find hex
  have hk : k < m ∧ u (k : ZMod m) ≠ v (k : ZMod m) := Nat.find_spec hex
  have hpref : ∀ j : ℕ, j < k → u (j : ZMod m) = v (j : ZMod m) := fun j hj ↦ by
    by_contra hjne; exact Nat.find_min hex hj ⟨lt_trans hj hk.1, hjne⟩
  rcases lt_trichotomy (u (k : ZMod m)) (v (k : ZMod m)) with hlt | heq | hgt
  · exact (evalWord_lt_of_prefix u v hk.1 hpref hlt).ne huv
  · exact hk.2 heq
  · exact (evalWord_lt_of_prefix v u hk.1 (fun j hj ↦ (hpref j hj).symm) hgt).ne huv.symm

/-- Identifying `wordOfZMod d` from a word evaluating to $d < 3^m - 1$. -/
theorem wordOfZMod_eq_of_evalWord_eq {m : ℕ} (hm : 0 < m) {d : ℕ}
    (hd : d < ternaryLen m) {dWord : ZMod m → Fin 3} (heval : evalWord dWord = d) :
    wordOfZMod (d : ZMod (ternaryLen m)) = dWord := by
  have _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  apply evalWord_injective hm
  rw [evalWord_wordOfZMod hm, ZMod.val_natCast_of_lt hd, heval]

private lemma val_mul_three_pow_eq_evalWord_shift {m : ℕ} (hm : 0 < m)
    {s : ZMod (ternaryLen m)} (k : ZMod m) :
    (s * (3 : ZMod (ternaryLen m)) ^ k.val).val = evalWord (shiftWord k (wordOfZMod s)) := by
  have _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  have _ : NeZero m := ⟨hm.ne'⟩
  have hcast :
      (evalWord (shiftWord k (wordOfZMod s)) : ZMod (ternaryLen m)) =
        s * (3 : ZMod (ternaryLen m)) ^ k.val := by
    conv_lhs => rw [← ZMod.natCast_zmod_val k]
    rw [natCast_evalWord_shiftWord hm (wordOfZMod s) k.val, evalWord_wordOfZMod hm s,
      ZMod.natCast_zmod_val]
  have hne2 : ∃ i : ZMod m, shiftWord k (wordOfZMod s) i ≠ 2 := by
    rcases exists_ne_two_wordOfZMod hm s with ⟨i, hi⟩
    exact ⟨i - k, by simpa [shiftWord] using hi⟩
  rw [← hcast, ZMod.val_natCast_of_lt (evalWord_lt_ternaryLen_of_exists_ne_two hm _ hne2)]

private lemma absCosetLeader_le_evalWord_shift {m : ℕ} (hm : 0 < m)
    {s : ZMod (ternaryLen m)} (k : ZMod m) :
    absCosetLeader (ternaryLen m) 3 s ≤ evalWord (shiftWord k (wordOfZMod s)) := by
  have _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  rw [← val_mul_three_pow_eq_evalWord_shift hm k]
  exact absCosetLeader_le_val
    (ZMod.mul_pow_mem_cyclotomicCoset (ZMod.self_mem_cyclotomicCoset _ 3 s) k.val)

private lemma absCosetLeader_le_evalWord_comp_shift {m : ℕ} (hm : 0 < m)
    {s : ZMod (ternaryLen m)} (k : ZMod m) :
    absCosetLeader (ternaryLen m) 3 s ≤ evalWord (compWord (shiftWord k (wordOfZMod s))) := by
  have _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  have hval := val_mul_three_pow_eq_evalWord_shift hm (s := s) k
  have hsum := evalWord_add_compWord (shiftWord k (wordOfZMod s))
  have hsub : ternaryLen m - (s * (3 : ZMod (ternaryLen m)) ^ k.val).val =
      evalWord (compWord (shiftWord k (wordOfZMod s))) := by omega
  exact hsub ▸ absCosetLeader_le_sub_val
    (ZMod.mul_pow_mem_cyclotomicCoset (ZMod.self_mem_cyclotomicCoset _ 3 s) k.val)

/-- Membership in $C_d$ from equality of a cyclic shift of `wordOfZMod s` with `wordOfZMod d`. -/
theorem mem_cyclotomicCoset_of_shiftWord_eq {m : ℕ} (hm : 0 < m)
    {s d : ZMod (ternaryLen m)} (k : ZMod m)
    (h : shiftWord k (wordOfZMod s) = wordOfZMod d) :
    s ∈ ZMod.cyclotomicCoset (ternaryLen m) 3 d := by
  have _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  have _ : NeZero m := ⟨hm.ne'⟩
  have hcast : s * (3 : ZMod (ternaryLen m)) ^ k.val = d := by
    calc s * (3 : ZMod (ternaryLen m)) ^ k.val
        = (evalWord (wordOfZMod s) : ZMod (ternaryLen m)) * (3 : ZMod (ternaryLen m)) ^ k.val := by
          rw [evalWord_wordOfZMod hm s, ZMod.natCast_zmod_val]
      _ = (evalWord (shiftWord (k.val : ZMod m) (wordOfZMod s)) : ZMod (ternaryLen m)) :=
          (natCast_evalWord_shiftWord hm (wordOfZMod s) k.val).symm
      _ = (evalWord (wordOfZMod d) : ZMod (ternaryLen m)) := by rw [ZMod.natCast_zmod_val, h]
      _ = d := by rw [evalWord_wordOfZMod hm d, ZMod.natCast_zmod_val]
  exact (ZMod.mem_cyclotomicCoset_comm (coprime_three_ternaryLen hm)).mp
    (ZMod.mem_cyclotomicCoset.mpr ⟨k.val, hcast.symm⟩)

/-- Membership in $C_{-d}$ from equality of a complemented cyclic shift of `wordOfZMod s` with
`wordOfZMod d`. -/
theorem mem_cyclotomicCoset_neg_of_comp_shiftWord_eq {m : ℕ} (hm : 0 < m)
    {s d : ZMod (ternaryLen m)} (k : ZMod m)
    (h : compWord (shiftWord k (wordOfZMod s)) = wordOfZMod d) :
    s ∈ ZMod.cyclotomicCoset (ternaryLen m) 3 (-d) := by
  have _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  have _ : NeZero m := ⟨hm.ne'⟩
  have hcast : (-s) * (3 : ZMod (ternaryLen m)) ^ k.val = d := by
    calc (-s) * (3 : ZMod (ternaryLen m)) ^ k.val
        = -((evalWord (wordOfZMod s) : ZMod (ternaryLen m)) *
            (3 : ZMod (ternaryLen m)) ^ k.val) := by
          rw [evalWord_wordOfZMod hm s, ZMod.natCast_zmod_val]; ring
      _ = -(evalWord (shiftWord (k.val : ZMod m) (wordOfZMod s)) : ZMod (ternaryLen m)) := by
          rw [natCast_evalWord_shiftWord hm (wordOfZMod s) k.val]
      _ = (evalWord (compWord (shiftWord k (wordOfZMod s))) : ZMod (ternaryLen m)) := by
          rw [ZMod.natCast_zmod_val, natCast_evalWord_compWord]
      _ = (evalWord (wordOfZMod d) : ZMod (ternaryLen m)) := by rw [h]
      _ = d := by rw [evalWord_wordOfZMod hm d, ZMod.natCast_zmod_val]
  have hmem' := (ZMod.mem_cyclotomicCoset_comm (coprime_three_ternaryLen hm)).mp
    (ZMod.mem_cyclotomicCoset.mpr ⟨k.val, hcast.symm⟩)
  rw [ZMod.cyclotomicCoset_neg, Finset.mem_image]
  exact ⟨-s, hmem', neg_neg s⟩

end CyclicTernaryWords

section CyclicPatternProps

/-- Smallest positive step $t \in \{1, \dots, m\}$ from `i` to the next index satisfying `P`. -/
noncomputable def nextStep {m : ℕ} [NeZero m] (P : ZMod m → Prop) [DecidablePred P]
    (i : ZMod m) (hi : P i) : ℕ :=
  Nat.find (⟨m, NeZero.pos m, by simpa using hi⟩ : ∃ t : ℕ, 0 < t ∧ P (i + t))

/-- Positivity of `nextStep`. -/
theorem nextStep_pos {m : ℕ} [NeZero m] (P : ZMod m → Prop) [DecidablePred P]
    {i : ZMod m} (hi : P i) : 0 < nextStep P i hi :=
  (Nat.find_spec (⟨m, NeZero.pos m, by simpa using hi⟩ : ∃ t : ℕ, 0 < t ∧ P (i + t))).1

/-- `P` holds at `i + nextStep P i hi`. -/
theorem nextStep_spec {m : ℕ} [NeZero m] (P : ZMod m → Prop) [DecidablePred P]
    {i : ZMod m} (hi : P i) : P (i + (nextStep P i hi : ZMod m)) :=
  (Nat.find_spec (⟨m, NeZero.pos m, by simpa using hi⟩ : ∃ t : ℕ, 0 < t ∧ P (i + t))).2

/-- `nextStep` is bounded above by $m$. -/
theorem nextStep_le {m : ℕ} [NeZero m] (P : ZMod m → Prop) [DecidablePred P]
    {i : ZMod m} (hi : P i) : nextStep P i hi ≤ m :=
  Nat.find_min' _ ⟨NeZero.pos m, by simpa using hi⟩

/-- `P` fails at every strictly intermediate offset $0 < r < \mathrm{nextStep}(i)$. -/
theorem not_of_lt_nextStep {m : ℕ} [NeZero m] (P : ZMod m → Prop) [DecidablePred P]
    {i : ZMod m} (hi : P i) {r : ℕ} (hr0 : 0 < r) (hr : r < nextStep P i hi) :
    ¬ P (i + (r : ZMod m)) := fun hP ↦
  Nat.find_min (⟨m, NeZero.pos m, by simpa using hi⟩ : ∃ t : ℕ, 0 < t ∧ P (i + t)) hr ⟨hr0, hP⟩

/-- Cyclic successor map on `{i : ZMod m // P i}` stepping forward by `nextStep`. -/
noncomputable def nextOcc {m : ℕ} [NeZero m] (P : ZMod m → Prop) [DecidablePred P]
    (x : {i : ZMod m // P i}) : {i : ZMod m // P i} :=
  ⟨x.1 + (nextStep P x.1 x.2 : ZMod m), nextStep_spec P x.2⟩

/-- `nextOcc P` is injective (hence a permutation of `{i : ZMod m // P i}`). -/
theorem nextOcc_injective {m : ℕ} [NeZero m] (P : ZMod m → Prop) [DecidablePred P] :
    Function.Injective (nextOcc P) := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ heq
  have heq' : a + (nextStep P a ha : ZMod m) = b + (nextStep P b hb : ZMod m) :=
    congrArg Subtype.val heq
  rcases lt_trichotomy (nextStep P a ha) (nextStep P b hb) with hlt | heqt | hgt
  · have ha0 := nextStep_pos P ha
    have hadd : b + ((nextStep P b hb - nextStep P a ha : ℕ) : ZMod m) = a := by
      rw [Nat.cast_sub (le_of_lt hlt)]; linear_combination heq'.symm
    exact False.elim (not_of_lt_nextStep P hb (by omega) (by omega) (hadd.symm ▸ ha))
  · have hcast : (nextStep P a ha : ZMod m) = (nextStep P b hb : ZMod m) := by rw [heqt]
    exact Subtype.ext (by linear_combination heq' - hcast)
  · have hb0 := nextStep_pos P hb
    have hadd : a + ((nextStep P a ha - nextStep P b hb : ℕ) : ZMod m) = b := by
      rw [Nat.cast_sub (le_of_lt hgt)]; linear_combination heq'
    exact False.elim (not_of_lt_nextStep P ha (by omega) (by omega) (hadd.symm ▸ hb))

/-- Partition sum identity $\sum_{x : P x} \mathrm{nextStep}(P, x) = m$. -/
theorem sum_nextStep_eq {m : ℕ} [NeZero m] (P : ZMod m → Prop) [DecidablePred P]
    (hne : ∃ i : ZMod m, P i) : ∑ x : {i : ZMod m // P i}, nextStep P x.1 x.2 = m := by
  classical
  let seg : {i : ZMod m // P i} → Finset (ZMod m) :=
    fun x ↦ (Finset.range (nextStep P x.1 x.2)).image (fun r : ℕ ↦ x.1 + (r : ZMod m))
  have hcard : ∀ x : {i : ZMod m // P i}, (seg x).card = nextStep P x.1 x.2 := fun x ↦ by
    have hinj : Set.InjOn (fun r : ℕ ↦ x.1 + (r : ZMod m))
        (Finset.range (nextStep P x.1 x.2)) := fun r₁ hr₁ r₂ hr₂ hr_eq ↦ by
      rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
      have hv := congrArg ZMod.val (show (r₁ : ZMod m) = (r₂ : ZMod m) by linear_combination hr_eq)
      have hle := nextStep_le P x.2
      rwa [ZMod.val_natCast_of_lt (lt_of_lt_of_le hr₁ hle),
        ZMod.val_natCast_of_lt (lt_of_lt_of_le hr₂ hle)] at hv
    dsimp [seg]; rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset {i : ZMod m // P i}) seg := by
    intro x _ y _ hxy
    change Disjoint (seg x) (seg y)
    rw [Finset.disjoint_left]
    rintro z hzx hzy
    dsimp [seg] at hzx hzy; rw [Finset.mem_image] at hzx hzy
    rcases hzx with ⟨r₁, hr₁, rfl⟩; rcases hzy with ⟨r₂, hr₂, hz_eq⟩
    rw [Finset.mem_range] at hr₁ hr₂
    rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
    · have hadd : y.1 + ((r₂ - r₁ : ℕ) : ZMod m) = x.1 := by
        rw [Nat.cast_sub (le_of_lt hlt)]; linear_combination hz_eq
      exact not_of_lt_nextStep P y.2 (by omega) (by omega) (hadd.symm ▸ x.2)
    · exact hxy (Subtype.ext (by linear_combination hz_eq.symm))
    · have hadd : x.1 + ((r₁ - r₂ : ℕ) : ZMod m) = y.1 := by
        rw [Nat.cast_sub (le_of_lt hgt)]; linear_combination hz_eq.symm
      exact not_of_lt_nextStep P x.2 (by omega) (by omega) (hadd.symm ▸ y.2)
  have huniv : Finset.univ.biUnion seg = (Finset.univ : Finset (ZMod m)) := by
    ext z; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    have hex_back : ∃ t : ℕ, P (z - (t : ZMod m)) := by
      rcases hne with ⟨i₀, hi₀⟩
      have hsub : z - ((z - i₀).val : ZMod m) = i₀ := by rw [ZMod.natCast_zmod_val]; ring
      exact ⟨(z - i₀).val, by rwa [hsub]⟩
    let t := Nat.find hex_back
    have ht_spec : P (z - (t : ZMod m)) := Nat.find_spec hex_back
    have ht_lt : t < nextStep P (z - (t : ZMod m)) ht_spec := by
      by_contra hge; push Not at hge
      have hpos := nextStep_pos P ht_spec
      have hsub : z - ((t - nextStep P (z - (t : ZMod m)) ht_spec : ℕ) : ZMod m) =
          (z - (t : ZMod m)) + (nextStep P (z - (t : ZMod m)) ht_spec : ZMod m) := by
        rw [Nat.cast_sub hge]; ring
      exact Nat.find_min hex_back (by omega : t - nextStep P (z - (t : ZMod m)) ht_spec < t)
        (hsub ▸ nextStep_spec P ht_spec)
    exact ⟨⟨z - (t : ZMod m), ht_spec⟩,
      Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht_lt, by ring⟩⟩
  calc ∑ x : {i : ZMod m // P i}, nextStep P x.1 x.2
      = ∑ x : {i : ZMod m // P i}, (seg x).card := Finset.sum_congr rfl fun x _ ↦ (hcard x).symm
    _ = (Finset.univ.biUnion seg).card := (Finset.card_biUnion hdisj).symm
    _ = (Finset.univ : Finset (ZMod m)).card := by rw [huniv]
    _ = m := ZMod.card m

/-- Forbidden cyclic ternary subword conditions satisfied by any non-trivial residue outside
$C_{\delta_1}$ whose absolute coset leader is at least a pattern beginning with $(0, 1, 2)$. -/
structure ForbiddenWordProps {m : ℕ} (w : ZMod m → Fin 3) : Prop where
  /-- Word is not identically `0`. -/
  not_const_zero : ¬ ∀ i, w i = 0
  /-- Word is not identically `1`. -/
  not_const_one : ¬ ∀ i, w i = 1
  /-- Word is not identically `2`. -/
  not_const_two : ¬ ∀ i, w i = 2
  /-- No consecutive `(0, 0)` block. -/
  no_zero_zero : ∀ i, ¬ (w i = 0 ∧ w (i + 1) = 0)
  /-- No consecutive `(2, 2)` block. -/
  no_two_two : ∀ i, ¬ (w i = 2 ∧ w (i + 1) = 2)
  /-- No consecutive `(0, 1, 1)` block. -/
  no_zero_one_one : ∀ i, ¬ (w i = 0 ∧ w (i + 1) = 1 ∧ w (i + 2) = 1)
  /-- No consecutive `(2, 1, 1)` block. -/
  no_two_one_one : ∀ i, ¬ (w i = 2 ∧ w (i + 1) = 1 ∧ w (i + 2) = 1)
  /-- No consecutive `(0, 1, 0)` block. -/
  no_zero_one_zero : ∀ i, ¬ (w i = 0 ∧ w (i + 1) = 1 ∧ w (i + 2) = 0)
  /-- No consecutive `(2, 1, 2)` block. -/
  no_two_one_two : ∀ i, ¬ (w i = 2 ∧ w (i + 1) = 1 ∧ w (i + 2) = 2)

/-- `ForbiddenWordProps` is preserved by `compWord`. -/
lemma ForbiddenWordProps.compWord {m : ℕ} {w : ZMod m → Fin 3}
    (hw : ForbiddenWordProps w) : ForbiddenWordProps (compWord w) :=
  ⟨fun h ↦ hw.not_const_two fun i ↦ compWord_eq_zero_iff.mp (h i),
   fun h ↦ hw.not_const_one fun i ↦ compWord_eq_one_iff.mp (h i),
   fun h ↦ hw.not_const_zero fun i ↦ compWord_eq_two_iff.mp (h i),
   fun i ⟨h0, h1⟩ ↦ hw.no_two_two i ⟨compWord_eq_zero_iff.mp h0, compWord_eq_zero_iff.mp h1⟩,
   fun i ⟨h0, h1⟩ ↦ hw.no_zero_zero i ⟨compWord_eq_two_iff.mp h0, compWord_eq_two_iff.mp h1⟩,
   fun i ⟨h0, h1, h2⟩ ↦ hw.no_two_one_one i
     ⟨compWord_eq_zero_iff.mp h0, compWord_eq_one_iff.mp h1, compWord_eq_one_iff.mp h2⟩,
   fun i ⟨h0, h1, h2⟩ ↦ hw.no_zero_one_one i
     ⟨compWord_eq_two_iff.mp h0, compWord_eq_one_iff.mp h1, compWord_eq_one_iff.mp h2⟩,
   fun i ⟨h0, h1, h2⟩ ↦ hw.no_two_one_two i
     ⟨compWord_eq_zero_iff.mp h0, compWord_eq_one_iff.mp h1, compWord_eq_zero_iff.mp h2⟩,
   fun i ⟨h0, h1, h2⟩ ↦ hw.no_zero_one_zero i
     ⟨compWord_eq_two_iff.mp h0, compWord_eq_one_iff.mp h1, compWord_eq_two_iff.mp h2⟩⟩

/-- `ForbiddenWordProps` is preserved by `shiftWord`. -/
lemma ForbiddenWordProps.shift {m : ℕ} {w : ZMod m → Fin 3}
    (hw : ForbiddenWordProps w) (k : ZMod m) : ForbiddenWordProps (shiftWord k w) := by
  refine ⟨fun h ↦ hw.not_const_zero fun i ↦ by simpa [shiftWord] using h (i - k),
    fun h ↦ hw.not_const_one fun i ↦ by simpa [shiftWord] using h (i - k),
    fun h ↦ hw.not_const_two fun i ↦ by simpa [shiftWord] using h (i - k),
    fun i ⟨h0, h1⟩ ↦ hw.no_zero_zero (i + k)
      ⟨h0, by simpa [shiftWord, add_assoc, add_comm 1 k] using h1⟩,
    fun i ⟨h0, h1⟩ ↦ hw.no_two_two (i + k)
      ⟨h0, by simpa [shiftWord, add_assoc, add_comm 1 k] using h1⟩,
    fun i ⟨h0, h1, h2⟩ ↦ hw.no_zero_one_one (i + k)
      ⟨h0, by simpa [shiftWord, add_assoc, add_comm 1 k] using h1,
        by simpa [shiftWord, add_assoc, add_comm 2 k] using h2⟩,
    fun i ⟨h0, h1, h2⟩ ↦ hw.no_two_one_one (i + k)
      ⟨h0, by simpa [shiftWord, add_assoc, add_comm 1 k] using h1,
        by simpa [shiftWord, add_assoc, add_comm 2 k] using h2⟩,
    fun i ⟨h0, h1, h2⟩ ↦ hw.no_zero_one_zero (i + k)
      ⟨h0, by simpa [shiftWord, add_assoc, add_comm 1 k] using h1,
        by simpa [shiftWord, add_assoc, add_comm 2 k] using h2⟩,
    fun i ⟨h0, h1, h2⟩ ↦ hw.no_two_one_two (i + k)
      ⟨h0, by simpa [shiftWord, add_assoc, add_comm 1 k] using h1,
        by simpa [shiftWord, add_assoc, add_comm 2 k] using h2⟩⟩

/-- Under `ForbiddenWordProps`, no two adjacent digits can both be `1`. -/
theorem ForbiddenWordProps.no_one_one {m : ℕ} [NeZero m] {w : ZMod m → Fin 3}
    (hw : ForbiddenWordProps w) (i : ZMod m) : ¬ (w i = 1 ∧ w (i + 1) = 1) := by
  rintro ⟨hi0, hi1⟩
  have hex : ∃ r : ℕ, w (i - (r : ZMod m)) ≠ 1 := by
    by_contra h; push Not at h
    exact hw.not_const_one fun j ↦ by
      have hsub : i - ((i - j).val : ZMod m) = j := by rw [ZMod.natCast_zmod_val]; ring
      exact hsub ▸ h (i - j).val
  let r := Nat.find hex
  have hr_spec : w (i - (r : ZMod m)) ≠ 1 := Nat.find_spec hex
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h0 ↦ hr_spec (by rw [h0]; simp [hi0])
  let j : ZMod m := i - (r : ZMod m)
  have hj1 : w (j + 1) = 1 := by
    by_contra hne
    have hlt : r - 1 < r := by omega
    have hj_eq : i - ((r - 1 : ℕ) : ZMod m) = j + 1 := by
      rw [Nat.cast_sub hr_pos]; dsimp [j]; ring
    exact Nat.find_min hex hlt (hj_eq ▸ hne)
  have hj2 : w (j + 2) = 1 := by
    rcases eq_or_ne r 1 with hr1 | hr2
    · rwa [show j + 2 = i + 1 by dsimp [j]; rw [hr1]; simp; ring]
    · have hlt : r - 2 < r := by omega
      have hj_eq : i - ((r - 2 : ℕ) : ZMod m) = j + 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ r)]; dsimp [j]; ring
      by_contra hne; exact Nat.find_min hex hlt (hj_eq ▸ hne)
  match hwj : w j with
  | 0 => exact hw.no_zero_one_one j ⟨hwj, hj1, hj2⟩
  | 1 => exact hr_spec hwj
  | 2 => exact hw.no_two_one_one j ⟨hwj, hj1, hj2⟩

/-- Under `ForbiddenWordProps`, every `1` is flanked either by `(0, _, 2)` or by `(2, _, 0)`. -/
theorem ForbiddenWordProps.one_neighbors {m : ℕ} [NeZero m] {w : ZMod m → Fin 3}
    (hw : ForbiddenWordProps w) {i : ZMod m} (hi : w i = 1) :
    (w (i - 1) = 0 ∧ w (i + 1) = 2) ∨ (w (i - 1) = 2 ∧ w (i + 1) = 0) := by
  have hprev : w (i - 1) ≠ 1 := fun hp ↦ hw.no_one_one (i - 1) ⟨hp, by simpa using hi⟩
  have hnext : w (i + 1) ≠ 1 := fun hn ↦ hw.no_one_one i ⟨hi, hn⟩
  match hp : w (i - 1), hn : w (i + 1) with
  | 0, 0 => exact False.elim (hw.no_zero_one_zero (i - 1)
      ⟨hp, by simpa using hi, by rwa [show i - 1 + 2 = i + 1 by ring]⟩)
  | 0, 1 => exact False.elim (hnext hn)
  | 0, 2 => exact Or.inl ⟨rfl, rfl⟩
  | 1, _ => exact False.elim (hprev hp)
  | 2, 0 => exact Or.inr ⟨rfl, rfl⟩
  | 2, 1 => exact False.elim (hnext hn)
  | 2, 2 => exact False.elim (hw.no_two_one_two (i - 1)
      ⟨hp, by simpa using hi, by rwa [show i - 1 + 2 = i + 1 by ring]⟩)

/-- Predicate expressing that every cyclic shift and complemented shift of `w` has `evalWord ≥ δ`.
-/
@[expose] def AbsLeaderGe {m : ℕ} (w : ZMod m → Fin 3) (delta : ℕ) : Prop :=
  (∀ k : ZMod m, delta ≤ evalWord (shiftWord k w)) ∧
  (∀ k : ZMod m, delta ≤ evalWord (compWord (shiftWord k w)))

/-- `AbsLeaderGe` is preserved by cyclic shifts. -/
lemma AbsLeaderGe.shift {m : ℕ} {w : ZMod m → Fin 3} {delta : ℕ}
    (h : AbsLeaderGe w delta) (k₀ : ZMod m) : AbsLeaderGe (shiftWord k₀ w) delta :=
  ⟨fun k ↦ by rw [shiftWord_add]; exact h.1 (k + k₀),
   fun k ↦ by rw [shiftWord_add]; exact h.2 (k + k₀)⟩

/-- `AbsLeaderGe` is preserved by digitwise complementation. -/
lemma AbsLeaderGe.comp {m : ℕ} {w : ZMod m → Fin 3} {delta : ℕ}
    (h : AbsLeaderGe w delta) : AbsLeaderGe (compWord w) delta :=
  ⟨fun k ↦ h.2 k,
   fun k ↦ by
    have heq : compWord (shiftWord k (compWord w)) = shiftWord k w := compWord_compWord _
    rw [heq]; exact h.1 k⟩

/-- Converting `delta ≤ absCosetLeader (ternaryLen m) 3 s` into `AbsLeaderGe (wordOfZMod s) delta`.
-/
theorem absLeaderGe_of_le_absCosetLeader {m : ℕ} (hm : 0 < m)
    {s : ZMod (ternaryLen m)} {delta : ℕ} (h : delta ≤ absCosetLeader (ternaryLen m) 3 s) :
    AbsLeaderGe (wordOfZMod s) delta :=
  ⟨fun k ↦ h.trans (absCosetLeader_le_evalWord_shift hm k),
   fun k ↦ h.trans (absCosetLeader_le_evalWord_comp_shift hm k)⟩

/-- Derives `ForbiddenWordProps (wordOfZMod s)` whenever `s ∉ {0, δ₁}`, `AbsLeaderGe` holds at
`delta`, and a witness word `dWord` of value `delta` begins with `(0, 1, 2)`. -/
theorem forbiddenWordProps_of_prefix {m : ℕ} (hm4 : 4 ≤ m)
    {s : ZMod (ternaryLen m)} (hs0 : s ≠ 0) (hs1 : s ≠ (delta1 m : ZMod (ternaryLen m)))
    {delta : ℕ} (habs : AbsLeaderGe (wordOfZMod s) delta)
    {dWord : ZMod m → Fin 3} (hdEval : evalWord dWord = delta)
    (hd0 : dWord 0 = 0) (hd1 : dWord 1 = 1) (hd2 : dWord 2 = 2) :
    ForbiddenWordProps (wordOfZMod s) := by
  have hm : 0 < m := by omega
  have _ : NeZero m := ⟨hm.ne'⟩
  have _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  set w := wordOfZMod s
  have hnot0 : ¬ ∀ i, w i = 0 := fun h ↦ hs0 ((ZMod.val_eq_zero _).mp (by
    rw [← evalWord_wordOfZMod hm s]
    dsimp [evalWord]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [show wordOfZMod s (i : ZMod m) = 0 from h (i : ZMod m)]; simp))
  have hnot1 : ¬ ∀ i, w i = 1 := by
    intro h
    have hcomp : compWord w = w := by ext i; rw [h i, compWord_apply_eq_one (h i)]
    have hsum := evalWord_add_compWord w
    rw [hcomp, evalWord_wordOfZMod hm s] at hsum
    have h2 := two_mul_delta1 m; have hlt := delta1_lt_ternaryLen hm
    exact hs1 ((ZMod.val_injective (ternaryLen m))
      ((by omega : s.val = delta1 m).trans (ZMod.val_natCast_of_lt hlt).symm))
  have hnot2 : ¬ ∀ i, w i = 2 := by
    rcases exists_ne_two_wordOfZMod hm s with ⟨i, hi⟩; exact fun hall ↦ hi (hall i)
  have hd0' : dWord ((0 : ℕ) : ZMod m) = 0 := by simpa using hd0
  have hd1' : dWord ((1 : ℕ) : ZMod m) = 1 := by simpa using hd1
  have hd2' : dWord ((2 : ℕ) : ZMod m) = 2 := by simpa using hd2
  have h2_ge : ∀ u : ZMod m → Fin 3, delta ≤ evalWord u →
      u ((0 : ℕ) : ZMod m) = 0 → ¬ (u ((1 : ℕ) : ZMod m) = 0) := fun u hle h0 h1 ↦ by
    have hlt : evalWord u < evalWord dWord := by
      refine evalWord_lt_of_prefix u dWord (by omega : 1 < m) ?_ (by rw [h1, hd1']; decide)
      intro j hj; obtain rfl : j = 0 := by omega
      rw [h0, hd0']
    rw [hdEval] at hlt; omega
  have h3_ge : ∀ u : ZMod m → Fin 3, delta ≤ evalWord u →
      u ((0 : ℕ) : ZMod m) = 0 → u ((1 : ℕ) : ZMod m) = 1 →
      ∀ c : Fin 3, c < 2 → ¬ (u ((2 : ℕ) : ZMod m) = c) := fun u hle h0 h1 c hc h2 ↦ by
    have hlt : evalWord u < evalWord dWord := evalWord_lt_of_prefix u dWord (by omega : 2 < m)
      (fun j hj ↦ by
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> [rw [h0, hd0']; rw [h1, hd1']])
      (by rw [h2, hd2']; exact hc)
    rw [hdEval] at hlt; omega
  refine ⟨hnot0, hnot1, hnot2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i ⟨h0, h1⟩
    exact h2_ge (shiftWord i w) (habs.1 i) (by simpa [shiftWord] using h0)
      (by simpa [shiftWord, add_comm] using h1)
  · intro i ⟨h0, h1⟩
    exact h2_ge (compWord (shiftWord i w)) (habs.2 i)
      (by simpa using compWord_apply_eq_zero (by simpa [shiftWord] using h0))
      (by simpa using compWord_apply_eq_zero (by simpa [shiftWord, add_comm] using h1))
  · intro i ⟨h0, h1, h2⟩
    exact h3_ge (shiftWord i w) (habs.1 i) (by simpa [shiftWord] using h0)
      (by simpa [shiftWord, add_comm] using h1) 1 (by decide)
      (by simpa [shiftWord, add_comm] using h2)
  · intro i ⟨h0, h1, h2⟩
    exact h3_ge (compWord (shiftWord i w)) (habs.2 i)
      (by simpa using compWord_apply_eq_zero (by simpa [shiftWord] using h0))
      (by simpa using compWord_apply_eq_one (by simpa [shiftWord, add_comm] using h1))
      1 (by decide) (by simpa using compWord_apply_eq_one (by simpa [shiftWord, add_comm] using h2))
  · intro i ⟨h0, h1, h2⟩
    exact h3_ge (shiftWord i w) (habs.1 i) (by simpa [shiftWord] using h0)
      (by simpa [shiftWord, add_comm] using h1) 0 (by decide)
      (by simpa [shiftWord, add_comm] using h2)
  · intro i ⟨h0, h1, h2⟩
    exact h3_ge (compWord (shiftWord i w)) (habs.2 i)
      (by simpa using compWord_apply_eq_zero (by simpa [shiftWord] using h0))
      (by simpa using compWord_apply_eq_one (by simpa [shiftWord, add_comm] using h1))
      0 (by decide)
      (by simpa using compWord_apply_eq_zero (by simpa [shiftWord, add_comm] using h2))

private def delta2EvenWord (m : ℕ) : ZMod m → Fin 3 :=
  fun i ↦ if i.val % 2 = 0 then 0 else 2

private lemma evalWord_delta2EvenWord {m : ℕ} (hm2 : 2 ≤ m) (hme : Even m) :
    evalWord (delta2EvenWord m) = delta2Even m := by
  have hm : 0 < m := by omega
  have _ : NeZero m := ⟨hm.ne'⟩
  have hmod2 : m % 2 = 0 := Nat.even_iff.mp hme
  have hshift : shiftWord 1 (delta2EvenWord m) = compWord (delta2EvenWord m) := by
    ext i; dsimp [shiftWord, compWord, delta2EvenWord]
    have hi_lt := i.val_lt
    have hval1 : (i + 1 : ZMod m).val = (i.val + 1) % m := by
      conv_lhs => rw [← ZMod.natCast_zmod_val i, ← Nat.cast_one, ← Nat.cast_add, ZMod.val_natCast]
    rw [hval1]
    by_cases hlast : i.val + 1 = m
    · rw [hlast, Nat.mod_self]; have hi_odd : i.val % 2 = 1 := by omega
      simp [hi_odd]
    · have hlt : i.val + 1 < m := by omega
      rw [Nat.mod_eq_of_lt hlt]
      by_cases he : i.val % 2 = 0
      · have ho : (i.val + 1) % 2 = 1 := by omega
        simp [he, ho]
      · have he1 : (i.val + 1) % 2 = 0 := by omega
        simp [he, he1]
  have h3 := three_mul_evalWord hm (delta2EvenWord m)
  have h0 : delta2EvenWord m 0 = 0 := by simp [delta2EvenWord]
  rw [h0, hshift] at h3
  have hsum := evalWord_add_compWord (delta2EvenWord m)
  have h4 := four_mul_delta2Even hme
  omega

/-- For even $m \ge 2$, any $s \notin C_{\delta_2}$ whose word satisfies `ForbiddenWordProps` must
contain the digit `1`. -/
theorem exists_one_of_forbiddenWordProps {m : ℕ} (hm2 : 2 ≤ m) (hme : Even m)
    {s : ZMod (ternaryLen m)}
    (hs2 : s ∉ ZMod.cyclotomicCoset (ternaryLen m) 3 (delta2Even m : ZMod (ternaryLen m)))
    (hw : ForbiddenWordProps (wordOfZMod s)) : ∃ i : ZMod m, wordOfZMod s i = 1 := by
  have hm : 0 < m := by omega
  have _ : NeZero m := ⟨hm.ne'⟩
  have _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  have hlt_d2 : delta2Even m < ternaryLen m := by
    have := four_mul_delta2Even hme; have := delta2Even_pos hm2 hme; omega
  have hd2_word := wordOfZMod_eq_of_evalWord_eq hm hlt_d2 (evalWord_delta2EvenWord hm2 hme)
  by_contra hnone; push Not at hnone
  have hw02 : ∀ i : ZMod m, wordOfZMod s i = 0 ∨ wordOfZMod s i = 2 := fun i ↦ by
    match h : wordOfZMod s i with | 0 => left; rfl | 1 => exact (hnone i h).elim | 2 => right; rfl
  have halt : ∀ i : ZMod m, wordOfZMod s (i + 1) = compWord (wordOfZMod s) i := fun i ↦ by
    rcases hw02 i with hi | hi <;> rcases hw02 (i + 1) with hi1 | hi1
    · exact False.elim (hw.no_zero_zero i ⟨hi, hi1⟩)
    · rw [compWord_apply_eq_two hi, hi1]
    · rw [compWord_apply_eq_zero hi, hi1]
    · exact False.elim (hw.no_two_two i ⟨hi, hi1⟩)
  have hstep : ∀ k : ℕ, wordOfZMod s (k : ZMod m) =
      if k % 2 = 0 then wordOfZMod s 0 else compWord (wordOfZMod s) 0 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show ((k + 1 : ℕ) : ZMod m) = (k : ZMod m) + 1 by push_cast; rfl, halt]
      by_cases hk : k % 2 = 0
      · have hk1 : (k + 1) % 2 ≠ 0 := by omega
        simp only [hk, hk1, ↓reduceIte] at ih ⊢
        rw [Fin.ext_iff, compWord_apply_val, compWord_apply_val, ih]
      · have hk1 : (k + 1) % 2 = 0 := by omega
        simp only [hk, hk1, ↓reduceIte] at ih ⊢
        have hcomp_eq : compWord (wordOfZMod s) (k : ZMod m) =
            compWord (compWord (wordOfZMod s)) 0 := by
          rw [Fin.ext_iff, compWord_apply_val, compWord_apply_val, ih]
        rw [hcomp_eq]; exact congrFun (compWord_compWord (wordOfZMod s)) 0
  rcases hw02 0 with h0 | h0
  · refine hs2 (mem_cyclotomicCoset_of_shiftWord_eq hm 0 ?_)
    rw [hd2_word]; ext i; dsimp [shiftWord, delta2EvenWord]
    rw [add_zero, ← ZMod.natCast_zmod_val i, hstep i.val, ZMod.val_natCast_of_lt i.val_lt]
    split_ifs <;> simp [h0, compWord_apply_eq_two h0]
  · refine hs2 (mem_cyclotomicCoset_of_shiftWord_eq hm 1 ?_)
    rw [hd2_word]; ext i; dsimp [shiftWord, delta2EvenWord]
    rw [← ZMod.natCast_zmod_val i, ← Nat.cast_one, ← Nat.cast_add, hstep (i.val + 1),
      ZMod.val_natCast_of_lt i.val_lt]
    by_cases he : i.val % 2 = 0
    · have ho : (i.val + 1) % 2 ≠ 0 := by omega
      simp [he, ho, compWord_apply_eq_zero h0]
    · have he1 : (i.val + 1) % 2 = 0 := by omega
      simp [he, he1, h0]

end CyclicPatternProps

end Papers.arxiv_2104_04193
