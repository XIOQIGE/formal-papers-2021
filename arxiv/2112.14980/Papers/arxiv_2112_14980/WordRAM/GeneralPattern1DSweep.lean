module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aya Bernstine, Yehonatan Mizrahi,
   "Efficiently Enumerating Scaled Copies of Point Set Patterns", arXiv:2112.14980v1,
   https://arxiv.org/abs/2112.14980. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14980.WordRAM.GeneralPattern1DProg

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-Dimensional Scaled Copy Enumeration (`d = 1`, `O_Q(n²)` Time, `O_Q(n)` Space)

This module proves the `d = 1` case of Intro Theorem 2 (`main.tex:99–101`) and Theorem 3.2
(`main.tex:294–296`): for every full-dimensional finite rational pattern `Q ⊂ ℝ¹` (equivalently
`|Q| ≥ 2`), a deterministic Word-RAM `StreamingEnumerator` enumerates every positively scaled
copy of `Q` in a distinct `n`-point integer set `P ⊂ ℤ¹` with zero duplicates in
`O_Q(n²)` (`= O_Q(n^(1 + 1/1))`) time and `O_Q(n)` space.

## Main definitions

* `decoded1DRow`: canonical decoded singleton-or-empty list of scaled copies for an ordered
  endpoint pair `(i, j)`.

## Main results

* `clientState_alloc1D`, `clientResult_alloc1D`: `Memory.alloc` state and result helpers.
* `theorem_scaled_copies_1d`: headline `d = 1` deterministic Word-RAM enumeration theorem.
-/

public section

namespace Papers.arxiv_2112_14980

open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

theorem clientState_alloc1D (s : Memory.State) (k : ℕ) :
    (Memory.spec 0).clientState s (Memory.alloc k) =
      ⟨clear s.mem s.frontier k, s.frontier + k⟩ := rfl

theorem clientResult_alloc1D (s : Memory.State) (k : ℕ) :
    (Memory.spec 0).clientResult s (Memory.alloc k) = s.frontier := rfl

/-! ### Functional Correctness of the Monotone Multi-Pointer 1D Sweep -/

/-- Decoded 1D copies anchored at sorted left index `i` for right index `j`. -/
@[expose] noncomputable def decoded1DRow {Q : Finset (Fin 1 → ℚ)} (F : Pattern1D Q)
    (P : List (Fin 1 → ℤ)) (ord : ℕ → ℕ) (i j : ℕ) :
    List (Finset (EuclideanSpace ℝ (Fin 1))) :=
  if h : i < P.length ∧ j < P.length ∧ ord i < P.length ∧ ord j < P.length then
    if ∀ m (hm : m < F.offs.length), ∃ p < P.length, ∃ hp : ord p < P.length,
        F.span * ((P[ord p]'hp) 0 - (P[ord i]'h.2.2.1) 0).toNat =
          F.offs[m] * ((P[ord j]'h.2.2.2) 0 - (P[ord i]'h.2.2.1) 0).toNat then
      [scaledCopy1D F ((P[ord i]'h.2.2.1) 0) ((P[ord j]'h.2.2.2) 0)]
    else []
  else []

theorem decoded1DRow_eq {Q : Finset (Fin 1 → ℚ)} (F : Pattern1D Q)
    (P : List (Fin 1 → ℤ)) (ord : ℕ → ℕ) (i j : ℕ) :
    decoded1DRow F P ord i j =
      if h : i < P.length ∧ j < P.length ∧ ord i < P.length ∧ ord j < P.length then
        if ∀ m (hm : m < F.offs.length), ∃ p < P.length, ∃ hp : ord p < P.length,
            F.span * ((P[ord p]'hp) 0 - (P[ord i]'h.2.2.1) 0).toNat =
              F.offs[m] * ((P[ord j]'h.2.2.2) 0 - (P[ord i]'h.2.2.1) 0).toNat then
          [scaledCopy1D F ((P[ord i]'h.2.2.1) 0) ((P[ord j]'h.2.2.2) 0)]
        else []
      else [] := rfl

private theorem pat1D_decode_tuple {Q : Finset (Fin 1 → ℚ)} (F : Pattern1D Q)
    {P : List (Fin 1 → ℤ)} {b i j : ℕ} {ord : ℕ → ℕ} (t : Memory.State)
    (hi : i < P.length) (hj : j < P.length) (hij : i < j)
    (hord_lt : ∀ k < P.length, ord k < P.length)
    (hord_mono : ∀ p q (hpq : p < q) (hq : q < P.length),
      (P[ord p]'(hord_lt p (lt_trans hpq hq))) 0 < (P[ord q]'(hord_lt q hq)) 0)
    (hex : ∀ k (_hk1 : 1 ≤ k) (hk2 : k + 1 < F.offs.length),
      ∃ hp : t.mem (p1dPtrs b F.offs.length P.length + k) < P.length,
        F.span * ((P[ord (t.mem (p1dPtrs b F.offs.length P.length + k))]'(hord_lt _ hp)) 0 -
          (P[ord i]'(hord_lt i hi)) 0).toNat =
        F.offs[k]'(by omega) *
          ((P[ord j]'(hord_lt j hj)) 0 - (P[ord i]'(hord_lt i hi)) 0).toNat) :
    decodePointTuple P (List.ofFn (fun k : Fin F.offs.length ↦
      ord (if k.1 = 0 then i else if k.1 + 1 = F.offs.length then j
        else t.mem (p1dPtrs b F.offs.length P.length + k.1)))) =
      scaledCopy1D F ((P[ord i]'(hord_lt i hi)) 0) ((P[ord j]'(hord_lt j hj)) 0) := by
  have hdecode_coord : ∀ (k : ℕ) (hk : k < F.offs.length)
      (hidx : ord (if k = 0 then i else if k + 1 = F.offs.length then j
        else t.mem (p1dPtrs b F.offs.length P.length + k)) < P.length),
      ((P[ord (if k = 0 then i else if k + 1 = F.offs.length then j
        else t.mem (p1dPtrs b F.offs.length P.length + k))]'hidx) 0 : ℝ) =
      ((P[ord i]'(hord_lt i hi)) 0 : ℝ) +
        (((P[ord j]'(hord_lt j hj)) 0 - (P[ord i]'(hord_lt i hi)) 0 : ℤ) : ℝ) /
          (F.span : ℝ) * (F.offs[k]'hk : ℝ) := by
    intro k hk hidx
    have hsp : (0 : ℝ) < (F.span : ℝ) := Nat.cast_pos.mpr F.span_pos
    have hji_gt : (P[ord i]'(hord_lt i hi)) 0 < (P[ord j]'(hord_lt j hj)) 0 := hord_mono i j hij hj
    by_cases h1 : k = 0
    · subst h1; simp [F.offs_zero]
    · by_cases h2 : k + 1 = F.offs.length
      · have hkl : k = F.xs.length - 1 := by rw [← F.offs_length]; omega
        have hpt : P[ord (if k = 0 then i else if k + 1 = F.offs.length then j
            else t.mem (p1dPtrs b F.offs.length P.length + k))]'hidx = P[ord j]'(hord_lt j hj) := by
          congr 1; exact congrArg ord (by simp [h1, h2])
        rw [hpt]; simp only [hkl, F.offs_last]
        rw [div_mul_cancel₀ _ hsp.ne']; push_cast; ring
      · obtain ⟨hp, hmul⟩ := hex k (by omega) (by omega)
        have hpt : P[ord (if k = 0 then i else if k + 1 = F.offs.length then j
            else t.mem (p1dPtrs b F.offs.length P.length + k))]'hidx =
            P[ord (t.mem (p1dPtrs b F.offs.length P.length + k))]'(hord_lt _ hp) := by
          congr 1; exact congrArg ord (by simp [h1, h2])
        rw [hpt]
        have hmul_r : (F.span : ℝ) *
            (((P[ord (t.mem (p1dPtrs b F.offs.length P.length + k))]'(hord_lt _ hp)) 0 -
              (P[ord i]'(hord_lt i hi)) 0).toNat : ℝ) =
            (F.offs[k]'hk : ℝ) *
            (((P[ord j]'(hord_lt j hj)) 0 - (P[ord i]'(hord_lt i hi)) 0).toNat : ℝ) := by
          exact_mod_cast hmul
        have hoff_pos : 0 < F.offs[k]'hk := by
          rw [← F.offs_zero]; exact F.offs_strictMono (by omega) hk
        have hpos_p : 0 < ((P[ord (t.mem (p1dPtrs b F.offs.length P.length +
          k))]'(hord_lt _ hp)) 0 -
            (P[ord i]'(hord_lt i hi)) 0).toNat := by
          have hpos_r : 0 < F.offs[k]'hk * ((P[ord j]'(hord_lt j hj)) 0 -
              (P[ord i]'(hord_lt i hi)) 0).toNat := Nat.mul_pos hoff_pos (by omega)
          by_contra h0; push Not at h0
          rw [Nat.le_zero.mp h0, mul_zero] at hmul; omega
        rw [toNat_sub_cast_real (by omega), toNat_sub_cast_real (le_of_lt hji_gt)] at hmul_r
        have hdiv : (((P[ord j]'(hord_lt j hj)) 0 - (P[ord i]'(hord_lt i hi)) 0 : ℤ) : ℝ) /
            (F.span : ℝ) * (F.offs[k]'hk : ℝ) =
            ((P[ord (t.mem (p1dPtrs b F.offs.length P.length + k))]'(hord_lt _ hp)) 0 : ℝ) -
              ((P[ord i]'(hord_lt i hi)) 0 : ℝ) := by
          rw [div_mul_eq_mul_div, div_eq_iff hsp.ne']; push_cast; linarith
        linarith
  ext v
  rw [scaledCopy1D_mem_iff F]
  have hlt_all : ∀ x ∈ List.ofFn (fun k : Fin F.offs.length ↦
      ord (if k.1 = 0 then i else if k.1 + 1 = F.offs.length then j
        else t.mem (p1dPtrs b F.offs.length P.length + k.1))), x < P.length := by
    intro x hx
    rw [List.mem_ofFn] at hx; obtain ⟨k, rfl⟩ := hx
    split_ifs with h1 h2
    · exact hord_lt i hi
    · exact hord_lt j hj
    · exact hord_lt _ (hex k.1 (by omega) (by omega)).1
  rw [decodePointTuple_of_lt P hlt_all, List.mem_toFinset, List.mem_pmap]
  constructor
  · rintro ⟨idx, hidx, rfl⟩
    rw [List.mem_ofFn] at hidx; obtain ⟨k, rfl⟩ := hidx
    refine ⟨k.1, k.2, ?_⟩
    simpa only [embedInt_apply] using hdecode_coord k.1 k.2 _
  · rintro ⟨m, hm, hv0⟩
    let idx := ord (if m = 0 then i else if m + 1 = F.offs.length then j
      else t.mem (p1dPtrs b F.offs.length P.length + m))
    have hidx_mem : idx ∈ List.ofFn (fun k : Fin F.offs.length ↦
        ord (if k.1 = 0 then i else if k.1 + 1 = F.offs.length then j
          else t.mem (p1dPtrs b F.offs.length P.length + k.1))) := by
      rw [List.mem_ofFn]; exact ⟨⟨m, hm⟩, rfl⟩
    refine ⟨idx, hidx_mem, ?_⟩
    ext ax; fin_cases ax
    change (embedInt (P[idx]'_)).ofLp 0 = v.ofLp 0
    rw [hv0]; simpa only [embedInt_apply, idx] using hdecode_coord m hm _

/-- Exact invariant for the `2 * s * n`-step monotone multi-pointer 1D sweep at fixed `i < n`. -/
theorem pat1DSweep_spec {w : ℕ} {Q : Finset (Fin 1 → ℚ)} (F : Pattern1D Q)
    {P : List (Fin 1 → ℤ)} {b i : ℕ} {s : Memory.State}
    (hn : 2 ≤ P.length) (hi : i < P.length)
    (hord_lt : ∀ k < P.length, s.mem (p1dOrd b + k) < P.length)
    (hord_mono : ∀ p q (hpq : p < q) (hq : q < P.length),
      (P[s.mem (p1dOrd b + p)]'(hord_lt p (lt_trans hpq hq))) 0 <
        (P[s.mem (p1dOrd b + q)]'(hord_lt q hq)) 0)
    (hin : ∀ p (hp : p < P.length), s.mem (2 + p) = Signed.encode ((P[p]'hp) 0))
    (hoffs : ∀ m (hm : m < F.offs.length), s.mem (p1dOffs b P.length + m) = F.offs[m])
    (hb2 : 2 + P.length ≤ b)
    (hfr : b + p1dAllocSz F.offs.length P.length ≤ s.frontier)
    (hwf : Memory.WellFormed w s)
    (hfit : Fits w (b + p1dAllocSz F.offs.length P.length + 40))
    (h2sn : Fits w (2 * F.offs.length * P.length + 2))
    (hxF : ∀ p < P.length, ∀ q < P.length,
      Fits w (s.mem (2 + p) + s.mem (2 + q) + 3) ∧
      Fits w (F.span * (s.mem (2 + p) + s.mem (2 + q) + 3) + 2)) :
    let n := P.length
    let slen := F.offs.length
    let ord : ℕ → ℕ := fun k ↦ s.mem (p1dOrd b + k)
    let c : Pat1DCursor := ⟨0, p1dOut b slen n, b, n, i⟩
    let s' := (Memory.spec 0).clientState s (pat1DStepProg slen F.span c)
    let c' := (Memory.spec 0).clientResult s (pat1DStepProg slen F.span c)
    Pat1DStepSafe slen F.span w c s ∧
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (pat1DStepProg slen F.span c)) ∧
    c' = (if i + 1 < n then ⟨0, p1dOut b slen n, b, n, i + 1⟩
          else ⟨1, p1dOut b slen n, b, n, i + 1⟩) ∧
    ModifiesTwoRanges (p1dPtrs b slen n) slen (p1dOut b slen n) (slen * (n + 1) + 1) s s' ∧
    slen ∣ (outputList s'.mem (p1dOut b slen n)).length ∧
    (chunkList slen (outputList s'.mem (p1dOut b slen n))).map (decodePointTuple P) =
      ((List.range (n - (i + 1))).map (fun d ↦ i + 1 + d)).flatMap (decoded1DRow F P ord i) ∧
    memoryCost (pat1DStepProg slen F.span c) s ≤ 20 * slen * n + 2 * slen + 6 := by
  dsimp only
  set n := P.length with hn_def
  set slen := F.offs.length with hslen_def
  have hs_ge : 2 ≤ slen := by rw [hslen_def, F.offs_length]; exact F.xs_len_ge
  let ord : ℕ → ℕ := fun k ↦ s.mem (p1dOrd b + k)
  let xI := s.mem (2 + ord i)
  have hxI_eq : xI = Signed.encode ((P[ord i]'(hord_lt i hi)) 0) := hin (ord i) (hord_lt i hi)
  have hsafe : Pat1DStepSafe slen F.span w ⟨0, p1dOut b slen n, b, n, i⟩ s :=
    ⟨hs_ge, hn, hi, hb2, hfr, hfit, h2sn, hord_lt,
      fun m hm ↦ by rw [hoffs m hm]; exact F.offs_le_span hm,
      fun p hp ↦ by rw [hin p hp]; exact signed_encode_ne_one _, hxF⟩
  obtain ⟨hv_fc, hm_fc, hfc_v, hc_fc⟩ := fillConstProg_spec (w := w) (s := s)
    ⟨p1dPtrs b slen n, slen, i⟩
    (by simp only [p1dPtrs_addr, p1dAllocSz_size] at hfr ⊢; nlinarith)
    (hfit.of_le (by simp only [p1dAllocSz_size]; nlinarith))
  dsimp only at hm_fc hfc_v hc_fc
  obtain ⟨s1, hs1_def⟩ : ∃ st : Memory.State,
      st = (Memory.spec 0).clientState s (fillConstProg ⟨p1dPtrs b slen n, slen, i⟩) := ⟨_, rfl⟩
  rw [← hs1_def] at hm_fc hfc_v
  have hs1_wf : Memory.WellFormed w s1 := by rw [hs1_def]; exact wellFormed_clientState _ hwf hv_fc
  have hsz_ge : 3 * n + 3 * slen + 4 ≤ p1dAllocSz slen n := by
    simp only [p1dAllocSz_size]; nlinarith
  let env : Pat1DSweepEnv :=
    ⟨p1dOrd b, p1dOffs b n, p1dPtrs b slen n, p1dOut b slen n, slen, F.span, n, i, xI⟩
  have hdiff_div2 : ∀ q (hq : q < n), i ≤ q →
      (Signed.encode ((P[ord q]'(hord_lt q hq)) 0 - (P[ord i]'(hord_lt i hi)) 0)) / 2 =
        ((P[ord q]'(hord_lt q hq)) 0 - (P[ord i]'(hord_lt i hi)) 0).toNat := by
    intro q hq hiq
    have hge : (P[ord i]'(hord_lt i hi)) 0 ≤ (P[ord q]'(hord_lt q hq)) 0 := by
      rcases eq_or_lt_of_le hiq with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (hord_mono i q hlt hq)
    rw [Signed.encode_div_two]; omega
  let pot (j m : ℕ) (t : Memory.State) : ℕ :=
    (∑ k ∈ Finset.Ico 1 (slen - 1), t.mem (p1dPtrs b slen n + k)) + (slen - 1) * j + (m - 1)
  let Inv (st : (ℕ × ℕ) × (ℕ × ℕ)) (t : Memory.State) : Prop :=
    let j := st.1.1; let m := st.1.2; let ok := st.2.1; let outCnt := st.2.2
    i + 1 ≤ j ∧ j ≤ n ∧ 1 ≤ m ∧ m < slen ∧ (ok = 0 ∨ ok = 1) ∧ outCnt ≤ j - (i + 1) ∧
    Memory.WellFormed w t ∧
    ModifiesTwoRanges (p1dPtrs b slen n) slen (p1dOut b slen n) (slen * (n + 1) + 1) s1 t ∧
    (∀ k, 1 ≤ k → k + 1 < slen →
      i ≤ t.mem (p1dPtrs b slen n + k) ∧ t.mem (p1dPtrs b slen n + k) ≤ n) ∧
    (∀ hj : j < n, ∀ k (hk1 : 1 ≤ k) (hk2 : k + 1 < slen),
      ∀ p (hp : p < t.mem (p1dPtrs b slen n + k)) (hp_n : p < n), i ≤ p →
      F.span * ((P[ord p]'(hord_lt p hp_n)) 0 - (P[ord i]'(hord_lt i hi)) 0).toNat <
      F.offs[k]'(by omega) * ((P[ord j]'(hord_lt j hj)) 0 - (P[ord i]'(hord_lt i hi)) 0).toNat) ∧
    (∀ hj : j < n,
      (∀ k (hk1 : 1 ≤ k) (hkm : k < m) (hk : k < slen) (hp : t.mem (p1dPtrs b slen n + k) < n),
        F.offs[k]'hk * ((P[ord j]'(hord_lt j hj)) 0 - (P[ord i]'(hord_lt i hi)) 0).toNat ≤
          F.span * ((P[ord (t.mem (p1dPtrs b slen n + k))]'(hord_lt _ hp)) 0 -
            (P[ord i]'(hord_lt i hi)) 0).toNat) ∧
      (ok = 1 ↔ ∀ k (hk1 : 1 ≤ k) (hkm : k < m) (hk : k < slen),
        ∃ hp : t.mem (p1dPtrs b slen n + k) < n,
          F.span * ((P[ord (t.mem (p1dPtrs b slen n + k))]'(hord_lt _ hp)) 0 -
            (P[ord i]'(hord_lt i hi)) 0).toNat =
          F.offs[k]'hk *
            ((P[ord j]'(hord_lt j hj)) 0 - (P[ord i]'(hord_lt i hi)) 0).toNat)) ∧
    (List.ofFn (fun u : Fin outCnt ↦
      decodePointTuple P (List.ofFn (fun k : Fin slen ↦
        t.mem (p1dOut b slen n + 1 + slen * u.1 + k.1))))) =
      ((List.range (j - (i + 1))).map (fun d ↦ i + 1 + d)).flatMap (decoded1DRow F P ord i)
  have hmono_j : ∀ j (hj : j + 1 < n) k (hk1 : 1 ≤ k) (hk2 : k + 1 < slen) p (hp : p < n),
      F.span * ((P[ord p]'(hord_lt p hp)) 0 - (P[ord i]'(hord_lt i hi)) 0).toNat <
        F.offs[k]'(by omega) *
          ((P[ord j]'(hord_lt j (by omega))) 0 - (P[ord i]'(hord_lt i hi)) 0).toNat →
      F.span * ((P[ord p]'(hord_lt p hp)) 0 - (P[ord i]'(hord_lt i hi)) 0).toNat <
        F.offs[k]'(by omega) * ((P[ord (j + 1)]'(hord_lt (j + 1) hj)) 0 -
          (P[ord i]'(hord_lt i hi)) 0).toNat := by
    intro j hj k hk1 hk2 p hp hlt
    have hlt_j : (P[ord j]'(hord_lt j (by omega))) 0 < (P[ord (j + 1)]'(hord_lt (j + 1) hj)) 0 :=
      hord_mono j (j + 1) (by omega) hj
    have hmul : F.offs[k]'(by omega) *
        ((P[ord j]'(hord_lt j (by omega))) 0 - (P[ord i]'(hord_lt i hi)) 0).toNat ≤
        F.offs[k]'(by omega) *
        ((P[ord (j + 1)]'(hord_lt (j + 1) hj)) 0 - (P[ord i]'(hord_lt i hi)) 0).toNat :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have hstep : ∀ st t, Inv st t →
      let res := (Memory.spec 0).clientResult t (pat1DSweepStep (env, st))
      let t' := (Memory.spec 0).clientState t (pat1DSweepStep (env, st))
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (pat1DSweepStep (env, st))) ∧
      Inv res t' ∧
      (st.1.1 < n → pot st.1.1 st.1.2 t + 1 ≤ pot res.1.1 res.1.2 t') ∧
      (res.1.1 = st.1.1 ∨ res.1.1 = st.1.1 + 1) ∧
      memoryCost (pat1DSweepStep (env, st)) t ≤
        if st.1.1 < n ∧ res.1.1 = st.1.1 + 1 then 4 * slen else 8 := by
    rintro ⟨⟨j, m⟩, ⟨ok, outCnt⟩⟩ t hinv
    obtain ⟨hj_ge, hj_le, hm1, hms, hok01, hoc_le, hwf_t, hmod_t, hptr_b, hlt_prev, hchk,
      hdec_pre⟩ := hinv
    dsimp only at hj_ge hj_le hm1 hms hok01 hoc_le hptr_b hlt_prev hchk hdec_pre
    have hfr_t : b + p1dAllocSz slen n ≤ t.frontier := by rw [hmod_t.1, hm_fc.1]; exact hfr
    have ht_ord : ∀ k < n, t.mem (p1dOrd b + k) = ord k := fun k hk ↦ by
      rw [hmod_t.2 _ (Or.inl (by rw [p1dOrd_addr]; simp only [p1dPtrs_addr]; omega))
        (Or.inl (by rw [p1dOrd_addr]; simp only [p1dOut_addr]; omega)),
        hm_fc.2 _ (Or.inl (by rw [p1dOrd_addr]; simp only [p1dPtrs_addr]; omega))]
    have ht_off : ∀ k (hk : k < slen), t.mem (p1dOffs b n + k) = F.offs[k] := fun k hk ↦ by
      rw [hmod_t.2 _ (Or.inl (by simp only [p1dOffs_addr, p1dPtrs_addr]; omega))
        (Or.inl (by simp only [p1dOffs_addr]; omega)),
        hm_fc.2 _ (Or.inl (by simp only [p1dOffs_addr, p1dPtrs_addr]; omega))]
      exact hoffs k hk
    have ht_in : ∀ p (hp : p < n), t.mem (2 + p) = Signed.encode ((P[p]'hp) 0) := fun p hp ↦ by
      rw [hmod_t.2 _ (Or.inl (by simp only [p1dPtrs_addr]; omega))
        (Or.inl (by simp only [p1dOut_addr]; omega)),
        hm_fc.2 _ (Or.inl (by simp only [p1dPtrs_addr]; omega))]
      exact hin p hp
    by_cases hj_ge_n : n ≤ j
    · rw [pat1DSweepStep_eq]; dsimp only [env]
      simp only [hj_ge_n, ↓reduceIte, StateTransitionSpec.clientResult_pure, memoryCost_pure]
      exact ⟨validHistory_pure w t _,
        ⟨hj_ge, hj_le, hm1, hms, hok01, hoc_le, hwf_t, hmod_t, hptr_b, hlt_prev, hchk, hdec_pre⟩,
        fun h ↦ by omega, Or.inl trivial, by split_ifs <;> omega⟩
    · have hj : j < n := by omega
      by_cases hm_lt : m + 1 < slen
      · let p := t.mem (p1dPtrs b slen n + m)
        obtain ⟨hp_ge, hp_le⟩ := hptr_b m hm1 hm_lt
        by_cases hp_lt : p < n
        · have hordP_eq : t.mem (p1dOrd b + p) = ord p := ht_ord p hp_lt
          have hordJ_eq : t.mem (p1dOrd b + j) = ord j := ht_ord j hj
          have hxP_eq : t.mem (2 + ord p) = Signed.encode ((P[ord p]'(hord_lt p hp_lt)) 0) :=
            ht_in (ord p) (hord_lt p hp_lt)
          have hxJ_eq : t.mem (2 + ord j) = Signed.encode ((P[ord j]'(hord_lt j hj)) 0) :=
            ht_in (ord j) (hord_lt j hj)
          have hoffM_eq : t.mem (p1dOffs b n + m) = F.offs[m]'(by omega) := ht_off m (by omega)
          obtain ⟨hv_sP, hst_sP, hres_sP, hc_sP⟩ := signedSubProg_spec (w := w)
            ((P[ord p]'(hord_lt p hp_lt)) 0) ((P[ord i]'(hord_lt i hi)) 0) t
          obtain ⟨hv_sJ, hst_sJ, hres_sJ, hc_sJ⟩ := signedSubProg_spec (w := w)
            ((P[ord j]'(hord_lt j hj)) 0) ((P[ord i]'(hord_lt i hi)) 0) t
          have hdP_eq : (Memory.spec 0).clientResult t
              (signedSubProg (t.mem (2 + ord p), xI)) / 2 =
              ((P[ord p]'(hord_lt p hp_lt)) 0 - (P[ord i]'(hord_lt i hi)) 0).toNat := by
            rw [hxP_eq, hxI_eq, hres_sP, hdiff_div2 p hp_lt hp_ge]
          have hdJ_eq : (Memory.spec 0).clientResult t
              (signedSubProg (t.mem (2 + ord j), xI)) / 2 =
              ((P[ord j]'(hord_lt j hj)) 0 - (P[ord i]'(hord_lt i hi)) 0).toNat := by
            rw [hxJ_eq, hxI_eq, hres_sJ, hdiff_div2 j hj (by omega)]
          have hst_sP' : (Memory.spec 0).clientState t
              (signedSubProg (t.mem (2 + ord p), xI)) = t := by
            rw [hxP_eq, hxI_eq]; exact hst_sP
          have hst_sJ' : (Memory.spec 0).clientState t
              (signedSubProg (t.mem (2 + ord j), xI)) = t := by
            rw [hxJ_eq, hxI_eq]; exact hst_sJ
          have hc_sP' : memoryCost (signedSubProg (t.mem (2 + ord p), xI)) t = 0 := by
            rw [hxP_eq, hxI_eq]; exact hc_sP
          have hc_sJ' : memoryCost (signedSubProg (t.mem (2 + ord j), xI)) t = 0 := by
            rw [hxJ_eq, hxI_eq]; exact hc_sJ
          let lhs := F.span * ((P[ord p]'(hord_lt p hp_lt)) 0 - (P[ord i]'(hord_lt i hi)) 0).toNat
          let rhs := F.offs[m]'(by omega) *
            ((P[ord j]'(hord_lt j hj)) 0 - (P[ord i]'(hord_lt i hi)) 0).toNat
          have hval_all : (Memory.spec w).ValidHistory t
              ((Memory.spec w).clientHistory t
                (pat1DSweepStep (env, ((j, m), (ok, outCnt))))) := by
            rw [pat1DSweepStep_eq]; dsimp only [env]
            simp only [hj_ge_n, hm_lt, ↓reduceIte]
            refine validHistory_read_bind (by simp only [p1dPtrs_addr]; omega) ?_
            change (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t
              (if p < n then _ else _))
            simp only [hp_lt, ↓reduceIte]
            refine validHistory_read_bind (by rw [p1dOrd_addr]; omega) ?_
            rw [hordP_eq]
            refine validHistory_read_bind (by have : ord p < n := hord_lt p hp_lt; omega) ?_
            refine validHistory_read_bind (by rw [p1dOrd_addr]; omega) ?_
            rw [hordJ_eq]
            refine validHistory_read_bind (by have : ord j < n := hord_lt j hj; omega) ?_
            refine validHistory_bind_step (by rw [hxP_eq, hxI_eq]; exact hv_sP) ?_
            rw [clientState_width, clientResult_width, hst_sP']
            refine validHistory_bind_step (by rw [hxJ_eq, hxI_eq]; exact hv_sJ) ?_
            rw [clientState_width, clientResult_width, hst_sJ']
            refine validHistory_read_bind (by simp only [p1dOffs_addr]; omega) ?_
            rw [hoffM_eq, hdP_eq, hdJ_eq]
            change (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t
              (if lhs < rhs then _ else _))
            by_cases hlt_lr : lhs < rhs
            · simp only [hlt_lr, ↓reduceIte]
              exact validHistory_write_bind (by simp only [p1dPtrs_addr]; omega)
                (hfit.of_le (by omega)) (validHistory_pure w _ _)
            · simp only [hlt_lr, ↓reduceIte]
              split_ifs <;> exact validHistory_pure w _ _
          have hc_all : memoryCost (pat1DSweepStep (env, ((j, m), (ok, outCnt)))) t ≤ 8 := by
            rw [pat1DSweepStep_eq]; dsimp only [env]
            simp only [hj_ge_n, hm_lt, ↓reduceIte]
            rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
            change 1 + memoryCost (if p < n then _ else _) t ≤ 8
            simp only [hp_lt, ↓reduceIte]
            rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hordP_eq,
              memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
              memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hordJ_eq,
              memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
              memoryCost_bind', hc_sP', hst_sP', memoryCost_bind', hc_sJ', hst_sJ',
              memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
              hoffM_eq, hdP_eq, hdJ_eq]
            change 1 + (1 + (1 + (1 + (1 + (0 + (0 + (1 +
              memoryCost (if lhs < rhs then _ else _) t))))))) ≤ 8
            by_cases hlt_lr : lhs < rhs
            · simp only [hlt_lr, ↓reduceIte]
              rw [memoryCost_bind', memoryCost_write, memoryCost_pure]; omega
            · simp only [hlt_lr, ↓reduceIte]
              have h0 : memoryCost (if lhs = rhs then pure ((j, m + 1), (ok, outCnt))
                else pure ((j, m + 1), (0, outCnt))) t = 0 := by split_ifs <;> rfl
              rw [h0]; omega
          have hst_pre : (Memory.spec 0).clientState t
              (pat1DSweepStep (env, ((j, m), (ok, outCnt)))) =
              (Memory.spec 0).clientState t (if lhs < rhs then do
                Memory.write (p1dPtrs b slen n + m) (p + 1); pure ((j, m), (ok, outCnt))
                else if lhs = rhs then pure ((j, m + 1), (ok, outCnt))
                else pure ((j, m + 1), (0, outCnt))) := by
            rw [pat1DSweepStep_eq]; dsimp only [env]
            simp only [hj_ge_n, hm_lt, ↓reduceIte]
            rw [clientState_bind_read]
            change (Memory.spec 0).clientState t (if p < n then _ else _) = _
            simp only [hp_lt, ↓reduceIte]
            rw [clientState_bind_read, hordP_eq, clientState_bind_read, clientState_bind_read,
              hordJ_eq, clientState_bind_read, StateTransitionSpec.clientState_bind, hst_sP',
              StateTransitionSpec.clientState_bind, hst_sJ', clientState_bind_read, hoffM_eq,
              hdP_eq, hdJ_eq]
          have hres_pre : (Memory.spec 0).clientResult t
              (pat1DSweepStep (env, ((j, m), (ok, outCnt)))) =
              (Memory.spec 0).clientResult t (if lhs < rhs then do
                Memory.write (p1dPtrs b slen n + m) (p + 1); pure ((j, m), (ok, outCnt))
                else if lhs = rhs then pure ((j, m + 1), (ok, outCnt))
                else pure ((j, m + 1), (0, outCnt))) := by
            rw [pat1DSweepStep_eq]; dsimp only [env]
            simp only [hj_ge_n, hm_lt, ↓reduceIte, clientResult_bind_read]
            change (Memory.spec 0).clientResult t (if p < n then _ else _) = _
            simp only [hp_lt, ↓reduceIte]
            rw [clientResult_bind_read, hordP_eq, clientResult_bind_read, clientResult_bind_read,
              hordJ_eq, clientResult_bind_read, StateTransitionSpec.clientResult_bind, hst_sP',
              StateTransitionSpec.clientResult_bind, hst_sJ', clientResult_bind_read, hoffM_eq,
              hdP_eq, hdJ_eq]
          by_cases hlt_lr : lhs < rhs
          · let t1 : Memory.State :=
              ⟨Function.update t.mem (p1dPtrs b slen n + m) (p + 1), t.frontier⟩
            have hwf_t1 : Memory.WellFormed w t1 := by
              refine ⟨hwf_t.1, fun a ↦ ?_⟩
              by_cases ha : a = p1dPtrs b slen n + m
              · subst ha; simp only [t1, Function.update_self]; exact hfit.of_le (by omega)
              · simp only [t1, Function.update_of_ne ha]; exact hwf_t.2 a
            have hm1_t : ModifiesTwoRanges (p1dPtrs b slen n) slen (p1dOut b slen n)
                (slen * (n + 1) + 1) t t1 :=
              (ModifiesRange.write (by omega) (by omega)).toTwoLeft
            have hst_all : (Memory.spec 0).clientState t
                (pat1DSweepStep (env, ((j, m), (ok, outCnt)))) = t1 := by
              rw [hst_pre]; simp only [hlt_lr, ↓reduceIte]; rw [clientState_bind_write]; rfl
            have hres_all : (Memory.spec 0).clientResult t
                (pat1DSweepStep (env, ((j, m), (ok, outCnt)))) = ((j, m), (ok, outCnt)) := by
              rw [hres_pre]; simp only [hlt_lr, ↓reduceIte]; rw [clientResult_bind_write]; rfl
            have hpot_inc : pot j m t + 1 ≤ pot j m t1 := by
              dsimp only [pot]
              have hm_mem : m ∈ Finset.Ico 1 (slen - 1) := Finset.mem_Ico.mpr ⟨hm1, by omega⟩
              have hsum : (∑ k ∈ Finset.Ico 1 (slen - 1), t1.mem (p1dPtrs b slen n + k)) =
                  (∑ k ∈ Finset.Ico 1 (slen - 1), t.mem (p1dPtrs b slen n + k)) + 1 := by
                rw [← Finset.add_sum_erase _ _ hm_mem, ← Finset.add_sum_erase _ _ hm_mem]
                have hrest : ∑ k ∈ (Finset.Ico 1 (slen - 1)).erase m,
                      t1.mem (p1dPtrs b slen n + k) =
                    ∑ k ∈ (Finset.Ico 1 (slen - 1)).erase m,
                      t.mem (p1dPtrs b slen n + k) := by
                  apply Finset.sum_congr rfl; intro k hk
                  have hne : k ≠ m := (Finset.mem_erase.mp hk).1
                  simp [t1, Function.update_of_ne (by omega :
                    p1dPtrs b slen n + k ≠ p1dPtrs b slen n + m)]
                rw [hrest]; simp only [t1, Function.update_self]; dsimp only [p]; omega
              omega
            refine ⟨hval_all, ?_, fun _ ↦ by rw [hst_all, hres_all]; exact hpot_inc,
              by rw [hres_all]; exact Or.inl rfl,
              by rw [hres_all]; simp only [Nat.left_eq_add, one_ne_zero, and_false,
                ↓reduceIte]; exact hc_all⟩
            rw [hst_all, hres_all]; dsimp only [Inv]
            refine ⟨hj_ge, hj_le, hm1, hms, hok01, hoc_le, hwf_t1, hmod_t.trans hm1_t,
              fun k hk1 hk2 ↦ ?_, fun hj' k hk1 hk2 q hq hq_n hiq ↦ ?_, fun hj' ↦ ?_, ?_⟩
            · by_cases hkm : k = m
              · subst hkm; simp only [t1, Function.update_self]; omega
              · simp only [t1, Function.update_of_ne (by omega :
                  p1dPtrs b slen n + k ≠ p1dPtrs b slen n + m)]
                exact hptr_b k hk1 hk2
            · by_cases hkm : k = m
              · subst hkm; simp only [t1, Function.update_self] at hq
                rcases eq_or_lt_of_le (show q ≤ p by omega) with rfl | hqp
                · exact hlt_lr
                · exact hlt_prev hj' k hk1 hk2 q hqp hq_n hiq
              · simp only [t1, Function.update_of_ne (by omega :
                  p1dPtrs b slen n + k ≠ p1dPtrs b slen n + m)] at hq
                exact hlt_prev hj' k hk1 hk2 q hq hq_n hiq
            · have hsame : ∀ k, 1 ≤ k → k < m → t1.mem (p1dPtrs b slen n + k) =
                  t.mem (p1dPtrs b slen n + k) := fun k _ hkm ↦
                Function.update_of_ne (by omega : p1dPtrs b slen n + k ≠ p1dPtrs b slen n + m) _ _
              refine ⟨fun k hk1 hkm hk hp' ↦ ?_, ?_⟩
              · have hp_t : t.mem (p1dPtrs b slen n + k) < n := by rwa [← hsame k hk1 hkm]
                have hpt : P[ord (t1.mem (p1dPtrs b slen n + k))]'(hord_lt _ hp') =
                    P[ord (t.mem (p1dPtrs b slen n + k))]'(hord_lt _ hp_t) := by
                  congr 1; exact congrArg ord (hsame k hk1 hkm)
                rw [hpt]; exact (hchk hj').1 k hk1 hkm hk hp_t
              · rw [(hchk hj').2]
                constructor <;> intro h k hk1 hkm hk
                · obtain ⟨hp_t, heq_t⟩ := h k hk1 hkm hk
                  have hp' : t1.mem (p1dPtrs b slen n + k) < n := by rwa [hsame k hk1 hkm]
                  refine ⟨hp', ?_⟩
                  have hpt : P[ord (t1.mem (p1dPtrs b slen n + k))]'(hord_lt _ hp') =
                      P[ord (t.mem (p1dPtrs b slen n + k))]'(hord_lt _ hp_t) := by
                    congr 1; exact congrArg ord (hsame k hk1 hkm)
                  rw [hpt]; exact heq_t
                · obtain ⟨hp', heq'⟩ := h k hk1 hkm hk
                  have hp_t : t.mem (p1dPtrs b slen n + k) < n := by rwa [← hsame k hk1 hkm]
                  refine ⟨hp_t, ?_⟩
                  have hpt : P[ord (t1.mem (p1dPtrs b slen n + k))]'(hord_lt _ hp') =
                      P[ord (t.mem (p1dPtrs b slen n + k))]'(hord_lt _ hp_t) := by
                    congr 1; exact congrArg ord (hsame k hk1 hkm)
                  rwa [hpt] at heq'
            · rw [← hdec_pre]
              apply List.ext_getElem (by simp); intro u hu1 _; simp only [List.getElem_ofFn]
              congr 1; apply List.ext_getElem (by simp); intro k hk1 _
              simp only [List.getElem_ofFn]
              exact Function.update_of_ne (by simp only [p1dPtrs_addr]; omega) _ _
          · let newOk := if lhs = rhs then ok else 0
            have hst_all : (Memory.spec 0).clientState t
                (pat1DSweepStep (env, ((j, m), (ok, outCnt)))) = t := by
              rw [hst_pre]; simp only [hlt_lr, ↓reduceIte]; split_ifs <;> rfl
            have hres_all : (Memory.spec 0).clientResult t
                (pat1DSweepStep (env, ((j, m), (ok, outCnt)))) =
                ((j, m + 1), (newOk, outCnt)) := by
              rw [hres_pre]; dsimp only [newOk]; simp only [hlt_lr, ↓reduceIte]; split_ifs <;> rfl
            refine ⟨hval_all, ?_, fun _ ↦ by rw [hst_all, hres_all]; dsimp only [pot]; omega,
              by rw [hres_all]; exact Or.inl rfl,
              by rw [hres_all]; simp only [Nat.left_eq_add, one_ne_zero, and_false,
                ↓reduceIte]; exact hc_all⟩
            rw [hst_all, hres_all]; dsimp only [Inv]
            refine ⟨hj_ge, hj_le, by omega, by omega,
              by dsimp only [newOk]; split_ifs <;> [exact hok01; exact Or.inl rfl],
              hoc_le, hwf_t, hmod_t, hptr_b, hlt_prev, fun hj' ↦ ?_, hdec_pre⟩
            refine ⟨fun k hk1 hkm hk hp' ↦ ?_, ?_⟩
            · rcases eq_or_lt_of_le (show k ≤ m by omega) with rfl | hlt_m
              · dsimp only [lhs, rhs, p] at hlt_lr; omega
              · exact (hchk hj').1 k hk1 hlt_m hk hp'
            · dsimp only [newOk]
              by_cases heq_lr : lhs = rhs
              · simp only [heq_lr, ↓reduceIte, (hchk hj').2]
                constructor
                · intro hall k hk1 hkm hk
                  rcases eq_or_lt_of_le (show k ≤ m by omega) with rfl | hlt_m
                  · exact ⟨hp_lt, heq_lr⟩
                  · exact hall k hk1 hlt_m hk
                · intro hall k hk1 hkm hk; exact hall k hk1 (by omega) hk
              · simp only [heq_lr, ↓reduceIte, zero_ne_one, false_iff]
                intro hall
                obtain ⟨_, heq'⟩ := hall m hm1 (by omega) (by omega)
                exact heq_lr heq'
        · have hst_all : (Memory.spec 0).clientState t
              (pat1DSweepStep (env, ((j, m), (ok, outCnt)))) = t := by
            rw [pat1DSweepStep_eq]; dsimp only [env]
            simp only [hj_ge_n, hm_lt, ↓reduceIte]; rw [clientState_bind_read]
            change (Memory.spec 0).clientState t (if p < n then _ else _) = t
            simp only [hp_lt, ↓reduceIte]; rfl
          have hres_all : (Memory.spec 0).clientResult t
              (pat1DSweepStep (env, ((j, m), (ok, outCnt)))) = ((j, m + 1), (0, outCnt)) := by
            rw [pat1DSweepStep_eq]; dsimp only [env]
            simp only [hj_ge_n, hm_lt, ↓reduceIte, clientResult_bind_read]
            change (Memory.spec 0).clientResult t (if p < n then _ else _) = _
            simp only [hp_lt, ↓reduceIte]; rfl
          have hval_all : (Memory.spec w).ValidHistory t
              ((Memory.spec w).clientHistory t
                (pat1DSweepStep (env, ((j, m), (ok, outCnt))))) := by
            rw [pat1DSweepStep_eq]; dsimp only [env]
            simp only [hj_ge_n, hm_lt, ↓reduceIte]
            refine validHistory_read_bind (by simp only [p1dPtrs_addr]; omega) ?_
            change (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t
              (if p < n then _ else _))
            simp only [hp_lt, ↓reduceIte]
            exact validHistory_pure w _ _
          have hc_all : memoryCost (pat1DSweepStep (env, ((j, m), (ok, outCnt)))) t ≤ 8 := by
            rw [pat1DSweepStep_eq]; dsimp only [env]
            simp only [hj_ge_n, hm_lt, ↓reduceIte]
            rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
            change 1 + memoryCost (if p < n then _ else _) t ≤ 8
            simp only [hp_lt, ↓reduceIte, memoryCost_pure]; omega
          refine ⟨hval_all, ?_, fun _ ↦ by rw [hst_all, hres_all]; dsimp only [pot]; omega,
            by rw [hres_all]; exact Or.inl rfl,
            by rw [hres_all]; simp only [Nat.left_eq_add, one_ne_zero, and_false,
              ↓reduceIte]; exact hc_all⟩
          rw [hst_all, hres_all]; dsimp only [Inv]
          refine ⟨hj_ge, hj_le, by omega, by omega, Or.inl rfl, hoc_le, hwf_t, hmod_t,
            hptr_b, hlt_prev, fun hj' ↦ ?_, hdec_pre⟩
          refine ⟨fun k hk1 hkm hk hp' ↦ ?_, ?_⟩
          · rcases eq_or_lt_of_le (show k ≤ m by omega) with rfl | hlt_m
            · exact (hp_lt hp').elim
            · exact (hchk hj').1 k hk1 hlt_m hk hp'
          · simp only [zero_ne_one, false_iff]
            intro hall
            exact hp_lt (hall m hm1 (by omega) (by omega)).1
      · have hm_eq : m = slen - 1 := by omega
        have hok_iff_ex : ok = 1 ↔
            ∀ k (hk : k < slen), ∃ p < n, ∃ hp : ord p < n,
              F.span * ((P[ord p]'hp) 0 - (P[ord i]'(hord_lt i hi)) 0).toNat =
                F.offs[k]'hk *
                  ((P[ord j]'(hord_lt j hj)) 0 - (P[ord i]'(hord_lt i hi)) 0).toNat := by
          rw [(hchk hj).2]
          constructor
          · intro hall k hk
            by_cases hk0 : k = 0
            · subst hk0; exact ⟨i, hi, hord_lt i hi, by simp [F.offs_zero]⟩
            · by_cases hkl : k + 1 = slen
              · have hkl' : k = F.xs.length - 1 := by rw [← F.offs_length]; omega
                exact ⟨j, hj, hord_lt j hj, by simp only [hkl', F.offs_last]⟩
              · obtain ⟨hp, hmul⟩ := hall k (by omega) (by omega) hk
                exact ⟨t.mem (p1dPtrs b slen n + k), hp, hord_lt _ hp, hmul⟩
          · intro hall k hk1 hkm hk
            obtain ⟨p, hp, _, hmul⟩ := hall k hk
            have hp_ge_i : i ≤ p := by
              by_contra hlt_i
              have hpi : (P[ord p]'(hord_lt p hp)) 0 < (P[ord i]'(hord_lt i hi)) 0 :=
                hord_mono p i (by omega) hi
              have h0 : ((P[ord p]'(hord_lt p hp)) 0 - (P[ord i]'(hord_lt i hi)) 0).toNat = 0 :=
                Int.toNat_of_nonpos (by omega)
              rw [h0, mul_zero] at hmul
              have hoff_pos : 0 < F.offs[k]'hk := by
                rw [← F.offs_zero]; exact F.offs_strictMono (by omega) hk
              have hj_pos : 0 <
                  ((P[ord j]'(hord_lt j hj)) 0 - (P[ord i]'(hord_lt i hi)) 0).toNat := by
                have hgt : (P[ord i]'(hord_lt i hi)) 0 < (P[ord j]'(hord_lt j hj)) 0 :=
                  hord_mono i j (by omega) hj
                exact Int.lt_toNat.mpr (by omega)
              have : 0 < F.offs[k]'hk *
                  ((P[ord j]'(hord_lt j hj)) 0 - (P[ord i]'(hord_lt i hi)) 0).toNat :=
                Nat.mul_pos hoff_pos hj_pos
              omega
            have hp_ge_ptr : t.mem (p1dPtrs b slen n + k) ≤ p := by
              by_contra hlt_ptr
              have := hlt_prev hj k hk1 (by omega) p (by omega) hp hp_ge_i
              omega
            have hptr_lt : t.mem (p1dPtrs b slen n + k) < n := lt_of_le_of_lt hp_ge_ptr hp
            have hge := (hchk hj).1 k hk1 hkm hk hptr_lt
            have hle_p : F.span * ((P[ord (t.mem (p1dPtrs b slen n + k))]'(hord_lt _ hptr_lt)) 0 -
                (P[ord i]'(hord_lt i hi)) 0).toNat ≤
                F.span * ((P[ord p]'(hord_lt p hp)) 0 - (P[ord i]'(hord_lt i hi)) 0).toNat := by
              apply Nat.mul_le_mul_left
              rcases eq_or_lt_of_le hp_ge_ptr with heq | hlt
              · have hpt : P[ord (t.mem (p1dPtrs b slen n + k))]'(hord_lt _ hptr_lt) =
                    P[ord p]'(hord_lt p hp) := by congr 1; exact congrArg ord heq
                rw [hpt]
              · have hgt : (P[ord (t.mem (p1dPtrs b slen n + k))]'(hord_lt _ hptr_lt)) 0 <
                    (P[ord p]'(hord_lt p hp)) 0 := hord_mono _ p hlt hp
                exact Int.toNat_le_toNat (by omega)
            exact ⟨hptr_lt, by omega⟩
        have hrange_step : ((List.range ((j + 1) - (i + 1))).map (fun d ↦ i + 1 + d)).flatMap
            (decoded1DRow F P ord i) =
            ((List.range (j - (i + 1))).map (fun d ↦ i + 1 + d)).flatMap (decoded1DRow F P ord i) ++
              decoded1DRow F P ord i j := by
          have hsub : (j + 1) - (i + 1) = (j - (i + 1)) + 1 := by omega
          rw [hsub, List.range_succ, List.map_append, List.flatMap_append]
          simp [show i + 1 + (j - (i + 1)) = j by omega]
        by_cases hok1 : ok = 1
        · have hex_all : ∀ k (hk1 : 1 ≤ k) (hk2 : k + 1 < slen),
              ∃ hp : t.mem (p1dPtrs b slen n + k) < n,
                F.span * ((P[ord (t.mem (p1dPtrs b slen n + k))]'(hord_lt _ hp)) 0 -
                  (P[ord i]'(hord_lt i hi)) 0).toNat =
                F.offs[k]'(by omega) *
                  ((P[ord j]'(hord_lt j hj)) 0 - (P[ord i]'(hord_lt i hi)) 0).toNat :=
            fun k hk1 hk2 ↦ ((hchk hj).2.mp hok1) k hk1 (by omega) (by omega)
          let emArgs : Emit1DArgs :=
            ⟨p1dOrd b, p1dPtrs b slen n, p1dOut b slen n, slen, outCnt, i, j⟩
          have hout_fr' : p1dOut b slen n + 1 + slen * (outCnt + 1) ≤ t.frontier := by
            have hmul : slen * (outCnt + 1) ≤ slen * n := Nat.mul_le_mul_left slen (by omega)
            simp only [p1dOut_addr, p1dAllocSz_size] at hfr_t ⊢; nlinarith
          obtain ⟨hv_em, hm_em, hem_v, hc_em⟩ := emit1DTupleProg_spec (w := w) emArgs (s := t)
            hs_ge (by dsimp only [emArgs]; rw [p1dOrd_addr]; omega)
            (by simp only [emArgs, p1dPtrs_addr]; omega) hout_fr'
            (Or.inl (by dsimp only [emArgs]; rw [p1dOrd_addr]; simp only [p1dOut_addr]; omega))
            (Or.inl (by simp only [emArgs, p1dPtrs_addr]; omega))
            hi hj (fun k hk1 hk2 ↦ (hex_all k hk1 hk2).1) hwf_t
          let t1 := (Memory.spec 0).clientState t (emit1DTupleProg emArgs)
          have hwf_t1 : Memory.WellFormed w t1 := wellFormed_clientState _ hwf_t hv_em
          have hm1_t : ModifiesTwoRanges (p1dPtrs b slen n) slen (p1dOut b slen n)
              (slen * (n + 1) + 1) t t1 := by
            have hmul : slen * outCnt + slen ≤ slen * (n + 1) := by
              rw [Nat.mul_succ]; have := Nat.mul_le_mul_left slen (show outCnt ≤ n by omega); omega
            exact ModifiesRange.toTwoRight
              ⟨hm_em.1, fun a ha ↦ hm_em.2 a (by dsimp only [emArgs] at ha ⊢; omega)⟩
          have ht1_ptrs : ∀ k < slen,
              t1.mem (p1dPtrs b slen n + k) = t.mem (p1dPtrs b slen n + k) :=
            fun k hk ↦ hm_em.2 _ (Or.inl (by simp only [emArgs, p1dPtrs_addr]; omega))
          have hst_all : (Memory.spec 0).clientState t
              (pat1DSweepStep (env, ((j, m), (ok, outCnt)))) = t1 := by
            rw [pat1DSweepStep_eq]; dsimp only [env]
            simp only [hj_ge_n, hm_lt, hok1, ↓reduceIte]
            rw [StateTransitionSpec.clientState_bind]; rfl
          have hres_all : (Memory.spec 0).clientResult t
              (pat1DSweepStep (env, ((j, m), (ok, outCnt)))) =
              ((j + 1, 1), (1, outCnt + 1)) := by
            rw [pat1DSweepStep_eq]; dsimp only [env]
            simp only [hj_ge_n, hm_lt, hok1, ↓reduceIte]
            rw [StateTransitionSpec.clientResult_bind]; rfl
          have hval_all : (Memory.spec w).ValidHistory t
              ((Memory.spec w).clientHistory t
                (pat1DSweepStep (env, ((j, m), (ok, outCnt))))) := by
            rw [pat1DSweepStep_eq]; dsimp only [env]
            simp only [hj_ge_n, hm_lt, hok1, ↓reduceIte]
            exact validHistory_bind_step hv_em (validHistory_pure w _ _)
          have hc_all : memoryCost (pat1DSweepStep (env, ((j, m), (ok, outCnt)))) t ≤ 4 * slen := by
            rw [pat1DSweepStep_eq]; dsimp only [env]
            simp only [hj_ge_n, hm_lt, hok1, ↓reduceIte]
            rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]
            exact hc_em
          have hpot_inc : pot j m t + 1 ≤ pot (j + 1) 1 t1 := by
            dsimp only [pot]
            have hsum : ∑ k ∈ Finset.Ico 1 (slen - 1), t1.mem (p1dPtrs b slen n + k) =
                ∑ k ∈ Finset.Ico 1 (slen - 1), t.mem (p1dPtrs b slen n + k) :=
              Finset.sum_congr rfl (fun k hk ↦ ht1_ptrs k (by rw [Finset.mem_Ico] at hk; omega))
            rw [hsum, Nat.mul_succ]; omega
          refine ⟨hval_all, ?_, fun _ ↦ by rw [hst_all, hres_all]; exact hpot_inc,
            by rw [hres_all]; exact Or.inr rfl,
            by rw [hres_all]; simp only [hj, and_self, ↓reduceIte]; exact hc_all⟩
          rw [hst_all, hres_all]; dsimp only [Inv]
          refine ⟨by omega, by omega, le_rfl, by omega, Or.inr rfl, by omega, hwf_t1,
            hmod_t.trans hm1_t,
              fun k hk1 hk2 ↦ by rw [ht1_ptrs k (by omega)]; exact hptr_b k hk1 hk2,
            fun hj' k hk1 hk2 q hq hq_n hiq ↦ by
              rw [ht1_ptrs k (by omega)] at hq
              exact hmono_j j hj' k hk1 hk2 q hq_n (hlt_prev hj k hk1 hk2 q hq hq_n hiq),
            fun _ ↦ ⟨fun _ h1 h2 _ _ ↦ by omega,
              by simp only [Order.lt_one_iff, Fin.isValue, true_iff]; intro _ h1 h2; omega⟩, ?_⟩
          rw [hrange_step, ← hdec_pre]
          have hdec_new : decodePointTuple P (List.ofFn (fun k : Fin slen ↦
              t1.mem (p1dOut b slen n + 1 + slen * outCnt + k.1))) =
              scaledCopy1D F ((P[ord i]'(hord_lt i hi)) 0) ((P[ord j]'(hord_lt j hj)) 0) := by
            have hfn : List.ofFn (fun k : Fin slen ↦
                t1.mem (p1dOut b slen n + 1 + slen * outCnt + k.1)) =
                List.ofFn (fun k : Fin slen ↦
                  ord (if k.1 = 0 then i else if k.1 + 1 = slen then j
                    else t.mem (p1dPtrs b slen n + k.1))) := by
              apply List.ext_getElem (by simp); intro k hk1 _
              have hk_lt : k < slen := by simpa using hk1
              simp only [List.getElem_ofFn]; rw [hem_v k hk_lt]
              have hpos_lt : (if k = 0 then i else if k + 1 = slen then j
                  else t.mem (p1dPtrs b slen n + k)) < n := by
                split_ifs with h1 h2
                · exact hi
                · exact hj
                · exact (hex_all k (by omega) (by omega)).1
              exact ht_ord _ hpos_lt
            rw [hfn]; exact pat1D_decode_tuple F t hi hj (by omega) hord_lt hord_mono hex_all
          have hrow_j : decoded1DRow F P ord i j =
              [scaledCopy1D F ((P[ord i]'(hord_lt i hi)) 0) ((P[ord j]'(hord_lt j hj)) 0)] := by
            have hall' : ∀ (m : ℕ) (hm : m < F.offs.length), ∃ p < P.length,
              ∃ hp : ord p < P.length,
                F.span * ((P[ord p]'hp) 0 - (P[ord i]'(hord_lt i hi)) 0).toNat =
                  F.offs[m]'hm *
                    ((P[ord j]'(hord_lt j hj)) 0 - (P[ord i]'(hord_lt i hi)) 0).toNat :=
              hok_iff_ex.mp hok1
            have h1 : i < P.length := hi
            have h2 : j < P.length := hj
            have h3 : ord i < P.length := hord_lt i hi
            have h4 : ord j < P.length := hord_lt j hj
            rw [decoded1DRow_eq]
            simp only [h1, h2, h3, h4, and_self, ↓reduceDIte, hall', implies_true, ↓reduceIte]
          rw [hrow_j]
          apply List.ext_getElem (by simp); intro u hu1 hu2
          have hu_le : u < outCnt + 1 := by simpa using hu1
          by_cases hlt_u : u < outCnt
          · rw [List.getElem_append_left (by simpa using hlt_u)]; simp only [List.getElem_ofFn]
            congr 1; apply List.ext_getElem (by simp); intro k hk1 _
            have hk_lt : k < slen := by simpa using hk1
            simp only [List.getElem_ofFn]
            have hmul : slen * u + k < slen * outCnt := by
              have := Nat.mul_le_mul_left slen (show u + 1 ≤ outCnt from hlt_u)
              rw [Nat.mul_succ] at this; omega
            exact hm_em.2 _ (Or.inl (by dsimp only [emArgs]; omega))
          · have hu_eq : u = outCnt := by omega
            subst hu_eq; rw [List.getElem_append_right (by simp)]
            simp only [List.length_ofFn, Nat.sub_self, List.getElem_singleton, List.getElem_ofFn]
            exact hdec_new
        · have hst_all : (Memory.spec 0).clientState t
              (pat1DSweepStep (env, ((j, m), (ok, outCnt)))) = t := by
            rw [pat1DSweepStep_eq]; dsimp only [env]; simp only [hj_ge_n, hm_lt, hok1,
              ↓reduceIte]; rfl
          have hres_all : (Memory.spec 0).clientResult t
              (pat1DSweepStep (env, ((j, m), (ok, outCnt)))) = ((j + 1, 1), (1, outCnt)) := by
            rw [pat1DSweepStep_eq]; dsimp only [env]; simp only [hj_ge_n, hm_lt, hok1,
              ↓reduceIte]; rfl
          have hval_all : (Memory.spec w).ValidHistory t
              ((Memory.spec w).clientHistory t
                (pat1DSweepStep (env, ((j, m), (ok, outCnt))))) := by
            rw [pat1DSweepStep_eq]; dsimp only [env]
            simp only [hj_ge_n, hm_lt, hok1, ↓reduceIte]; exact validHistory_pure w _ _
          have hc_all : memoryCost (pat1DSweepStep (env, ((j, m), (ok, outCnt)))) t = 0 := by
            rw [pat1DSweepStep_eq]; dsimp only [env]
            simp only [hj_ge_n, hm_lt, hok1, ↓reduceIte, memoryCost_pure]
          have hpot_inc : pot j m t + 1 ≤ pot (j + 1) 1 t := by
            dsimp only [pot]; rw [Nat.mul_succ]; omega
          have hrow_j : decoded1DRow F P ord i j = [] := by
            have hnot' : ¬ ∀ (m : ℕ) (hm : m < F.offs.length),
                ∃ p < P.length, ∃ hp : ord p < P.length,
                F.span * ((P[ord p]'hp) 0 - (P[ord i]'(hord_lt i hi)) 0).toNat =
                  F.offs[m]'hm *
                    ((P[ord j]'(hord_lt j hj)) 0 - (P[ord i]'(hord_lt i hi)) 0).toNat :=
              fun h ↦ hok1 (hok_iff_ex.mpr h)
            have h1 : i < P.length := hi
            have h2 : j < P.length := hj
            have h3 : ord i < P.length := hord_lt i hi
            have h4 : ord j < P.length := hord_lt j hj
            rw [decoded1DRow_eq]
            simp only [h1, h2, h3, h4, and_self, ↓reduceDIte, hnot', ↓reduceIte]
          refine ⟨hval_all, ?_, fun _ ↦ by rw [hst_all, hres_all]; exact hpot_inc,
            by rw [hres_all]; exact Or.inr rfl, by rw [hres_all, hc_all]; omega⟩
          rw [hst_all, hres_all]; dsimp only [Inv]
          refine ⟨by omega, by omega, le_rfl, by omega, Or.inr rfl, by omega, hwf_t, hmod_t,
            hptr_b, fun hj' k hk1 hk2 q hq hq_n hiq ↦
              hmono_j j hj' k hk1 hk2 q hq_n (hlt_prev hj k hk1 hk2 q hq hq_n hiq),
            fun _ ↦ ⟨fun _ h1 h2 _ _ ↦ by omega,
              by simp only [Order.lt_one_iff, Fin.isValue, true_iff]; intro _ h1 h2; omega⟩, ?_⟩
          rw [hrange_step, hrow_j, List.append_nil]; exact hdec_pre
  have hloop : ∀ rem st t, Inv st t →
      let res := (Memory.spec 0).clientResult t (iterate pat1DSweepStep env rem st)
      let t' := (Memory.spec 0).clientState t (iterate pat1DSweepStep env rem st)
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate pat1DSweepStep env rem st)) ∧
      Inv res t' ∧
      (res.1.1 = n ∨ pot st.1.1 st.1.2 t + rem ≤ pot res.1.1 res.1.2 t') ∧
      memoryCost (iterate pat1DSweepStep env rem st) t ≤ 8 * rem + 4 * slen * (n - st.1.1) := by
    intro rem
    induction rem with
    | zero =>
      intro st t hinv
      exact ⟨validHistory_pure w t _, hinv,
        Or.inr (by dsimp only [iterate, pot]; exact le_rfl), by simp [iterate]⟩
    | succ rem ih =>
      intro st t hinv
      obtain ⟨hv1, hinv1, hpot1, hj_or, hc1⟩ := hstep st t hinv
      let res1 := (Memory.spec 0).clientResult t (pat1DSweepStep (env, st))
      let t1 := (Memory.spec 0).clientState t (pat1DSweepStep (env, st))
      obtain ⟨hv2, hinv2, hpot2, hc2⟩ := ih res1 t1 hinv1
      refine ⟨(validHistory_bind w _ _ t).mpr ⟨hv1, by
          rw [clientResult_width, clientState_width]; exact hv2⟩,
        by rw [clientResult_iterate_succ, clientState_iterate_succ]; exact hinv2, ?_, ?_⟩
      · rw [clientResult_iterate_succ, clientState_iterate_succ]
        rcases hpot2 with hdone | hinc
        · exact Or.inl hdone
        · by_cases hjn : st.1.1 < n
          · exact Or.inr (by have := hpot1 hjn; dsimp only [res1, t1] at hinc; omega)
          · have hst_n : st.1.1 = n := by have := hinv.2.1; omega
            have hr1_n : res1.1.1 = n := by
              dsimp only [res1] at hj_or ⊢
              rcases hj_or with h1 | h2
              · omega
              · have := hinv1.2.1; omega
            have hnoop_all : ∀ r st' t', st'.1.1 = n →
                (Memory.spec 0).clientResult t' (iterate pat1DSweepStep env r st') = st' := by
              intro r; induction r with
              | zero => intro _ _ _; rfl
              | succ r ihr =>
                intro st' t' hst'
                rw [clientResult_iterate_succ]
                have hnoop : pat1DSweepStep (env, st') = pure st' := by
                  rw [pat1DSweepStep_eq]; dsimp only [env]
                  have hge : n ≤ st'.1.1 := by omega
                  simp only [hge, ↓reduceIte]
                rw [hnoop]
                change (Memory.spec 0).clientResult t' (iterate pat1DSweepStep env r st') = st'
                exact ihr st' t' hst'
            exact Or.inl (by rw [hnoop_all rem res1 t1 hr1_n]; exact hr1_n)
      · rw [show iterate pat1DSweepStep env (rem + 1) st =
            (pat1DSweepStep (env, st)).bind (iterate pat1DSweepStep env rem) from rfl,
          memoryCost_bind]
        change memoryCost (pat1DSweepStep (env, st)) t +
          memoryCost (iterate pat1DSweepStep env rem res1) t1 ≤ _
        rcases hj_or with h1 | h2
        · have hnot : ¬ (st.1.1 < n ∧ res1.1.1 = st.1.1 + 1) := by dsimp only [res1]; omega
          simp only [show ¬ (st.1.1 < n ∧
              ((Memory.spec 0).clientResult t (pat1DSweepStep (env, st))).1.1 = st.1.1 + 1) from
            hnot, ↓reduceIte] at hc1
          have h1' : res1.1.1 = st.1.1 := h1
          rw [h1'] at hc2; omega
        · by_cases hjn : st.1.1 < n
          · simp only [hjn, h2, and_self, ↓reduceIte] at hc1
            have h2' : res1.1.1 = st.1.1 + 1 := h2
            have hsub : n - st.1.1 = (n - res1.1.1) + 1 := by omega
            have hmul4 : 4 * slen * (n - st.1.1) = 4 * slen * (n - res1.1.1) + 4 * slen := by
              rw [hsub, Nat.mul_succ]
            omega
          · have : st.1.1 = n := by have := hinv.2.1; omega
            have := hinv1.2.1; omega
  have hinv0 : Inv ((i + 1, 1), (1, 0)) s1 := by
    dsimp only [Inv]
    exact ⟨le_rfl, by omega, le_rfl, by omega, Or.inr rfl, Nat.zero_le _, hs1_wf,
      (ModifiesRange.refl _ _ _).toTwoLeft,
      fun k hk1 hk2 ↦ by rw [hfc_v k (by omega)]; exact ⟨le_rfl, by omega⟩,
      fun _ k hk1 hk2 p hp _ hiq ↦ by rw [hfc_v k (by omega)] at hp; omega,
      fun _ ↦ ⟨fun _ h1 h2 _ _ ↦ by omega,
        by simp only [Order.lt_one_iff, Fin.isValue, true_iff]; intro _ h1 h2; omega⟩, by simp⟩
  obtain ⟨hv_sw, hinv_end, hdone_or, hc_sw⟩ := hloop (2 * slen * n) ((i + 1, 1), (1, 0)) s1 hinv0
  clear hloop hstep hmono_j hinv0
  obtain ⟨stEnd, hstEnd_def⟩ : ∃ x, x = (Memory.spec 0).clientResult s1
      (iterate pat1DSweepStep env (2 * slen * n) ((i + 1, 1), (1, 0))) := ⟨_, rfl⟩
  obtain ⟨s2, hs2_def⟩ : ∃ x, x = (Memory.spec 0).clientState s1
      (iterate pat1DSweepStep env (2 * slen * n) ((i + 1, 1), (1, 0))) := ⟨_, rfl⟩
  rw [← hstEnd_def, ← hs2_def] at hinv_end hdone_or
  have hj_end : stEnd.1.1 = n := by
    rcases hdone_or with h1 | h2
    · exact h1
    · by_contra hne
      have hj_lt : stEnd.1.1 < n := lt_of_le_of_ne hinv_end.2.1 hne
      have hsum_le : ∑ k ∈ Finset.Ico 1 (slen - 1), s2.mem (p1dPtrs b slen n + k) ≤
          (slen - 2) * n := by
        calc ∑ k ∈ Finset.Ico 1 (slen - 1), s2.mem (p1dPtrs b slen n + k)
            ≤ ∑ _k ∈ Finset.Ico 1 (slen - 1), n :=
              Finset.sum_le_sum (fun k hk ↦ (hinv_end.2.2.2.2.2.2.2.2.1 k
                (Finset.mem_Ico.mp hk).1 (by have := (Finset.mem_Ico.mp hk).2; omega)).2)
          _ = (slen - 2) * n := by simp [Nat.card_Ico]; omega
      have hpot_lt : pot stEnd.1.1 stEnd.1.2 s2 < 2 * slen * n := by
        dsimp only [pot]
        have hm_lt' : stEnd.1.2 < slen := hinv_end.2.2.2.1
        have h1 : (slen - 1) * stEnd.1.1 ≤ (slen - 1) * (n - 1) := Nat.mul_le_mul_left _ (by omega)
        have h2' : (slen - 2) * n + (slen - 1) * (n - 1) + (slen - 1) ≤ 2 * slen * n - 1 := by
          zify [show 1 ≤ slen by omega, show 2 ≤ slen by omega, show 1 ≤ n by omega,
            show 1 ≤ 2 * slen * n by nlinarith]
          nlinarith
        omega
      omega
  let s3 : Memory.State :=
    ⟨Function.update s2.mem (p1dOut b slen n) (slen * stEnd.2.2), s2.frontier⟩
  have hcnt_le : stEnd.2.2 ≤ n := by
    have := hinv_end.2.2.2.2.2.1; omega
  have hst_all : (Memory.spec 0).clientState s
      (pat1DStepProg slen F.span ⟨0, p1dOut b slen n, b, n, i⟩) = s3 := by
    rw [pat1DStepProg_eq]; simp only [pat1DSweepProg_eq]
    rw [clientState_bind_read, clientState_bind_read, StateTransitionSpec.clientState_bind,
      ← hs1_def, StateTransitionSpec.clientState_bind, ← hstEnd_def, ← hs2_def,
      clientState_bind_write]
    split_ifs <;> rfl
  have hres_all : (Memory.spec 0).clientResult s
      (pat1DStepProg slen F.span ⟨0, p1dOut b slen n, b, n, i⟩) =
      if i + 1 < n then ⟨0, p1dOut b slen n, b, n, i + 1⟩
      else ⟨1, p1dOut b slen n, b, n, i + 1⟩ := by
    rw [pat1DStepProg_eq]; simp only [pat1DSweepProg_eq]
    rw [clientResult_bind_read, clientResult_bind_read, StateTransitionSpec.clientResult_bind,
      ← hs1_def, StateTransitionSpec.clientResult_bind, ← hstEnd_def, ← hs2_def,
      clientResult_bind_write]
    split_ifs <;> rfl
  have hm_all : ModifiesTwoRanges (p1dPtrs b slen n) slen (p1dOut b slen n)
      (slen * (n + 1) + 1) s s3 :=
    hm_fc.toTwoLeft.trans (hinv_end.2.2.2.2.2.2.2.1.trans
      (ModifiesRange.write (by omega) (by omega)).toTwoRight)
  have hout_len : (outputList s3.mem (p1dOut b slen n)).length = slen * stEnd.2.2 := by
    simp [outputList, s3]
  have hchunk_ofFn : ∀ (f : ℕ → ℕ) (k : ℕ),
      chunkList slen (List.ofFn (fun t : Fin (slen * k) ↦ f t.1)) =
        List.ofFn (fun u : Fin k ↦ List.ofFn (fun m : Fin slen ↦ f (slen * u.1 + m.1))) := by
    intro f k; induction k generalizing f with
    | zero => simp [chunkList_nil]
    | succ k ih =>
      have hne : List.ofFn (fun t : Fin (slen * (k + 1)) ↦ f t.1) ≠ [] := by
        intro h; have := congrArg List.length h; simp at this; omega
      rw [chunkList_take_drop (by omega) hne,
        show (List.ofFn (fun t : Fin (slen * (k + 1)) ↦ f t.1)).take slen =
            List.ofFn (fun m : Fin slen ↦ f (slen * 0 + m.1)) by
          apply List.ext_getElem
            (by simp only [List.length_take, List.length_ofFn, inf_eq_left]
                rw [Nat.mul_succ]; omega)
          intro m hm1 _; simp,
        show (List.ofFn (fun t : Fin (slen * (k + 1)) ↦ f t.1)).drop slen =
            List.ofFn (fun t : Fin (slen * k) ↦ f (slen + t.1)) by
          apply List.ext_getElem (by simp [Nat.mul_succ]); intro m hm1 _; simp,
        ih (fun t ↦ f (slen + t))]
      apply List.ext_getElem (by simp); intro u hu1 _
      cases u with
      | zero => simp
      | succ u =>
        simp only [List.getElem_cons_succ, List.getElem_ofFn]
        apply List.ext_getElem (by simp); intro m hm1 _
        simp only [List.getElem_ofFn]; congr 1; ring
  have hout_eq : outputList s3.mem (p1dOut b slen n) =
      List.ofFn (fun t : Fin (slen * stEnd.2.2) ↦ s2.mem (p1dOut b slen n + 1 + t.1)) := by
    unfold outputList; simp only [s3, Function.update_self]
    apply List.ext_getElem (by simp)
    intro t ht1 _
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
      Function.update_of_ne (by omega : p1dOut b slen n + 1 + t ≠ p1dOut b slen n)]
  have hdec_final :
      (chunkList slen (outputList s3.mem (p1dOut b slen n))).map (decodePointTuple P) =
        ((List.range (n - (i + 1))).map (fun d ↦ i + 1 + d)).flatMap (decoded1DRow F P ord i) := by
    rw [hout_eq, hchunk_ofFn (fun t ↦ s2.mem (p1dOut b slen n + 1 + t)) stEnd.2.2, List.map_ofFn]
    have hpre := hinv_end.2.2.2.2.2.2.2.2.2.2.2; rw [hj_end] at hpre; rw [← hpre]
    apply List.ext_getElem (by simp); intro u hu1 _
    simp only [List.getElem_ofFn, Function.comp_apply]
    congr 1; apply List.ext_getElem (by simp); intro k hk1 _
    simp only [List.getElem_ofFn]; congr 1; omega
  refine ⟨hsafe, ?_, hres_all, by rw [hst_all]; exact hm_all,
    by rw [hst_all, hout_len]; exact dvd_mul_right _ _,
    by rw [hst_all]; exact hdec_final, ?_⟩
  · rw [pat1DStepProg_eq]; simp only [pat1DSweepProg_eq]
    refine validHistory_read_bind (by rw [p1dOrd_addr]; omega) ?_
    refine validHistory_read_bind (by have := hord_lt i hi; omega) ?_
    refine validHistory_bind_step hv_fc ?_; rw [clientState_width, ← hs1_def]
    refine validHistory_bind_step hv_sw ?_
    rw [clientState_width, clientResult_width, ← hs2_def, ← hstEnd_def]
    refine validHistory_write_bind
      (by rw [hinv_end.2.2.2.2.2.2.2.1.1, hm_fc.1]; simp only [p1dOut_addr]; omega)
      (hfit.of_le (by
        have h1 : slen * stEnd.2.2 ≤ slen * n := Nat.mul_le_mul_left slen hcnt_le
        have h2 : slen * n ≤ p1dAllocSz slen n := by
          simp only [p1dAllocSz_size]; rw [Nat.add_mul]; omega
        omega))
      ?_
    by_cases hi1 : i + 1 < n
    · simp only [hi1, ↓reduceIte]; exact validHistory_pure w _ _
    · simp only [hi1, ↓reduceIte]; exact validHistory_pure w _ _
  · rw [pat1DStepProg_eq]; simp only [pat1DSweepProg_eq]
    rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
      memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
      memoryCost_bind', ← hs1_def, memoryCost_bind', ← hstEnd_def, ← hs2_def,
      memoryCost_bind', memoryCost_write]
    have hcost_eq : memoryCost
        (if i + 1 < n then pure (⟨0, p1dOut b slen n, b, n, i + 1⟩ : Pat1DCursor)
         else pure (⟨1, p1dOut b slen n, b, n, i + 1⟩ : Pat1DCursor))
        ((Memory.spec 0).clientState s2 (Memory.write (p1dOut b slen n) (slen * stEnd.2.2))) =
          0 := by
      by_cases hi1 : i + 1 < n
      · simp only [hi1, ↓reduceIte, memoryCost_pure]
      · simp only [hi1, ↓reduceIte, memoryCost_pure]
    rw [hcost_eq]
    have hc_sw' : memoryCost
        (iterate pat1DSweepStep
          { ord := p1dOrd b, offsBuf := p1dOffs b n, ptrs := p1dPtrs b slen n,
            outBuf := p1dOut b slen n, s := slen, span := F.span, n := n, idxI := i,
            xI := s.mem (2 + s.mem (p1dOrd b + i)) }
          (2 * slen * n) ((i + 1, 1), (1, 0))) s1 ≤
        8 * (2 * slen * n) + 4 * slen * (n - (i + 1)) := hc_sw
    have hmul : 4 * slen * (n - (i + 1)) ≤ 4 * slen * n := Nat.mul_le_mul_left _ (by omega)
    have h2 : 8 * (2 * slen * n) + 4 * slen * n = 20 * slen * n := by ring
    omega

end Papers.arxiv_2112_14980
