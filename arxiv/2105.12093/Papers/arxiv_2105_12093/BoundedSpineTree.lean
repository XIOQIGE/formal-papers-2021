module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Svein Høgemo, Benjamin Bergougnoux, Ulrik
   Brandes, Christophe Paul, Jan Arne Telle, "On Dasgupta's hierarchical clustering objective
   and its relation to other graph parameters", arXiv:2105.12093,
   https://arxiv.org/abs/2105.12093. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_12093.BoundedSpineTreeDP
public import Papers.arxiv_2105_12093.BoundedSpineTreeCorrect
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import Papers.arxiv_2105_12093.BoundedSpineTreePolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `n^{O(d_G)}` Complexity of `DC-value` and `VPT-sum` on Bounded-Spine Trees

This module formalizes Theorem `thm:boundedspinetree` (`main.tex:576-595`) of `arXiv:2105.12093`:
for any tree `G` whose spine tree has `d_G = spineLeafCount G` leaves, both `DC-value(G)` and
`VPT-sum(G)` can be computed in `n^{O(d_G)}` time on a single fixed multi-tape Turing machine
(`Turing.MultiTapeTM.ComputableInO`).

## Main results

* `dcValue_boundedSpineTree_time`: `solveBoundedSpineDC` is computable in multi-tape TM time and
  space `O(((encGraph G).length + 2) ^ (K * (execSpineLeafCount G + 1)))` and equals
  `dcValue G.induced` on every tree `G`.
* `vptSum_boundedSpineTree_time`: `solveBoundedSpineVPT` is computable in multi-tape TM time and
  space `O(((encGraph G).length + 2) ^ (K * (execSpineLeafCount G + 1)))` and equals
  `vptSum G.induced` on every tree `G`.
* `exists_graphEncoding_of_simpleGraph`: every finite simple graph on `n` vertices admits an
  explicit `Cslib.Complexity.Graph` encoding of bit-length `≤ 20 * (n + 1) ^ 3`.
* `dcValue_vptSum_boundedSpineTree`: Theorem `thm:boundedspinetree` (`main.tex:576-595`) in
  abstract finite-tree form: single fixed machines compute `dcValue T` and `vptSum T` for every
  finite tree `T` in time `(Fintype.card V + 2) ^ (K * (spineLeafCount T + 1))`.
-/

public section

namespace Papers.arxiv_2105_12093

open SimpleGraph Cslib.Complexity Cslib.GenericRAM Turing.MultiTapeTM ComputableInPolyTime

universe u

private lemma polytime_sd_n :
    ComputableInPolyTime (fun sd : SpineData => sd.1.1.1) encSpineData encUnary :=
  (fst encUnary encUnary).comp ((fst (encPair encUnary encUnary) encUnary).comp
    (fst (encPair (encPair encUnary encUnary) encUnary)
      (encPair (encList encUnary) (encList encBits))))

private lemma polytime_sd_m :
    ComputableInPolyTime (fun sd : SpineData => sd.1.1.2) encSpineData encUnary :=
  (snd encUnary encUnary).comp ((fst (encPair encUnary encUnary) encUnary).comp
    (fst (encPair (encPair encUnary encUnary) encUnary)
      (encPair (encList encUnary) (encList encBits))))

private lemma polytime_sd_d :
    ComputableInPolyTime (fun sd : SpineData => sd.1.2) encSpineData encUnary :=
  (snd (encPair encUnary encUnary) encUnary).comp
    (fst (encPair (encPair encUnary encUnary) encUnary)
      (encPair (encList encUnary) (encList encBits)))

private lemma polytime_sd_adj :
    ComputableInPolyTime (fun sd : SpineData => sd.2.2) encSpineData (encList encBits) :=
  (snd (encList encUnary) (encList encBits)).comp
    (snd (encPair (encPair encUnary encUnary) encUnary)
      (encPair (encList encUnary) (encList encBits)))

private lemma polytime_sd_dpPar :
    ComputableInPolyTime (fun sd : SpineData => (sd.1.1, sd.2)) encSpineData encDPPar :=
  ((fst (encPair encUnary encUnary) encUnary).comp
    (fst (encPair (encPair encUnary encUnary) encUnary)
      (encPair (encList encUnary) (encList encBits)))).prod
    (snd (encPair (encPair encUnary encUnary) encUnary)
      (encPair (encList encUnary) (encList encBits)))

/-! ### `n^{O(d_G)}` Bound Algebra -/

private def expBound (K : ℕ) (G : Cslib.Complexity.Graph) : ℕ :=
  ((encGraph G).length + 2) ^ (K * (execSpineLeafCount G + 1))

private lemma expBound_pos (K : ℕ) (G : Cslib.Complexity.Graph) : 1 ≤ expBound K G :=
  Nat.one_le_pow _ _ (by omega)

private lemma expBound_mono {K₁ K₂ : ℕ} (h : K₁ ≤ K₂) (G : Cslib.Complexity.Graph) :
    expBound K₁ G ≤ expBound K₂ G :=
  Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ h)

private lemma le_expBound_one (G : Cslib.Complexity.Graph) :
    (encGraph G).length + 2 ≤ expBound 1 G := by
  unfold expBound
  have h1 : 1 ≤ 1 * (execSpineLeafCount G + 1) := by omega
  calc (encGraph G).length + 2
      = ((encGraph G).length + 2) ^ 1 := (pow_one _).symm
    _ ≤ ((encGraph G).length + 2) ^ (1 * (execSpineLeafCount G + 1)) :=
      Nat.pow_le_pow_right (by omega) h1

private lemma const_le_expBound (c : ℕ) (G : Cslib.Complexity.Graph) :
    c ≤ expBound c G := by
  unfold expBound
  have h1 : c ≤ 2 ^ c := Nat.le_of_lt (Nat.lt_two_pow_self)
  have h2 : 2 ^ c ≤ ((encGraph G).length + 2) ^ c := Nat.pow_le_pow_left (by omega) c
  have h3 : c ≤ c * (execSpineLeafCount G + 1) := Nat.le_mul_of_pos_right c (Nat.succ_pos _)
  exact h1.trans (h2.trans (Nat.pow_le_pow_right (by omega) h3))

private lemma expBound_mul (K₁ K₂ : ℕ) (G : Cslib.Complexity.Graph) :
    expBound K₁ G * expBound K₂ G ≤ expBound (K₁ + K₂) G := by
  unfold expBound
  rw [← pow_add, ← add_mul]

private lemma expBound_add (K₁ K₂ : ℕ) (G : Cslib.Complexity.Graph) :
    expBound K₁ G + expBound K₂ G ≤ expBound (max K₁ K₂ + 1) G := by
  have h1 : expBound K₁ G ≤ expBound (max K₁ K₂) G := expBound_mono (le_max_left _ _) G
  have h2 : expBound K₂ G ≤ expBound (max K₁ K₂) G := expBound_mono (le_max_right _ _) G
  have htwo : 2 ≤ expBound 1 G := (by omega : 2 ≤ (encGraph G).length + 2).trans (le_expBound_one G)
  calc expBound K₁ G + expBound K₂ G
      ≤ 2 * expBound (max K₁ K₂) G := by omega
    _ ≤ expBound 1 G * expBound (max K₁ K₂) G := Nat.mul_le_mul_right _ htwo
    _ ≤ expBound (1 + max K₁ K₂) G := expBound_mul 1 (max K₁ K₂) G
    _ = expBound (max K₁ K₂ + 1) G := by rw [Nat.add_comm]

private lemma expBound_pow (K deg : ℕ) (G : Cslib.Complexity.Graph) :
    (expBound K G) ^ deg ≤ expBound (K * deg) G := by
  unfold expBound
  rw [← pow_mul]
  refine Nat.pow_le_pow_right (by omega) ?_
  have : K * (execSpineLeafCount G + 1) * deg = K * deg * (execSpineLeafCount G + 1) := by ring
  omega

private lemma poly_expBound_le (c deg K : ℕ) (G : Cslib.Complexity.Graph) :
    c * (expBound K G + 1) ^ deg ≤ expBound (c + (K + 1) * deg) G := by
  have h1 : expBound K G + 1 ≤ expBound (K + 1) G := by
    calc expBound K G + 1
        ≤ expBound K G + expBound 0 G := Nat.add_le_add_left (expBound_pos 0 G) _
      _ ≤ expBound (max K 0 + 1) G := expBound_add K 0 G
      _ = expBound (K + 1) G := by simp
  calc c * (expBound K G + 1) ^ deg
      ≤ expBound c G * (expBound (K + 1) G) ^ deg :=
        Nat.mul_le_mul (const_le_expBound c G) (Nat.pow_le_pow_left h1 deg)
    _ ≤ expBound c G * expBound ((K + 1) * deg) G :=
        Nat.mul_le_mul_left _ (expBound_pow (K + 1) deg G)
    _ ≤ expBound (c + (K + 1) * deg) G := expBound_mul c ((K + 1) * deg) G

private lemma poly_len_le_expBound (c deg : ℕ) (G : Cslib.Complexity.Graph) :
    c * ((encGraph G).length + 1) ^ deg ≤ expBound (c + 2 * deg) G := by
  have h1 : (encGraph G).length + 1 ≤ expBound 1 G + 1 := by
    have := le_expBound_one G; omega
  exact (Nat.mul_le_mul_left c (Nat.pow_le_pow_left h1 deg)).trans (poly_expBound_le c deg 1 G)

private lemma expBound_lin (a b K : ℕ) (G : Cslib.Complexity.Graph) :
    a * expBound K G + b ≤ expBound (a + b + K) G := by
  have hpos := expBound_pos K G
  have h1 : a * expBound K G + b ≤ (a + b) * expBound K G := by nlinarith
  exact h1.trans ((Nat.mul_le_mul_right _ (const_le_expBound (a + b) G)).trans
    (expBound_mul (a + b) K G))

private lemma encNat_length_le_self (n : ℕ) : (encNat n).length ≤ n := by
  change n.bits.length ≤ n
  rw [Nat.size_eq_bits_len, Nat.size_le]
  exact Nat.lt_two_pow_self

private lemma computableInO_of_polyTime {β : Type*} {encB : β ↪ List Bool}
    {f : Cslib.Complexity.Graph → β} (hf : ComputableInPolyTime f encGraph encB) :
    ∃ K : ℕ, ComputableInO f encGraph encB (expBound K) (expBound K) := by
  obtain ⟨Tf, Sf, hTf, hSf, hfo⟩ := hf.exists_computableInO
  obtain ⟨ct, dt, hct⟩ := hTf.exists_le
  obtain ⟨cs, ds, hcs⟩ := hSf.exists_le
  refine ⟨max (ct + 2 * dt) (cs + 2 * ds), hfo.mono_le (fun G => ?_) (fun G => ?_)⟩
  · exact (hct G).trans ((poly_len_le_expBound ct dt G).trans (expBound_mono (le_max_left _ _) G))
  · exact (hcs G).trans ((poly_len_le_expBound cs ds G).trans (expBound_mono (le_max_right _ _) G))

private lemma computableInO_comp_polyTime {β γ : Type*} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {f : β → γ} {g : Cslib.Complexity.Graph → β} {K : ℕ}
    (hf : ComputableInPolyTime f encB encC)
    (hg : ComputableInO g encGraph encB (expBound K) (expBound K)) :
    ∃ K' : ℕ, ComputableInO (f ∘ g) encGraph encC (expBound K') (expBound K') := by
  obtain ⟨Tf, Sf, hTf, hSf, hfo⟩ := hf.exists_computableInO
  obtain ⟨ct, dt, hct⟩ := hTf.exists_le
  obtain ⟨cs, ds, hcs⟩ := hSf.exists_le
  obtain ⟨cl, hcl⟩ := hg.length_le
  let KL := cl + (K + 1) * 1
  have hlen : ∀ G, (encB (g G)).length ≤ expBound KL G := fun G =>
    (hcl G).trans (by simpa [KL] using poly_expBound_le cl 1 K G)
  let Kt := max K (ct + (KL + 1) * dt) + 1
  let Ks := max K (cs + (KL + 1) * ds) + 1
  refine ⟨max Kt Ks, (hfo.comp hg).mono_le (fun G => ?_) (fun G => ?_)⟩
  · have htf : Tf (g G) ≤ expBound (ct + (KL + 1) * dt) G :=
      (hct (g G)).trans ((Nat.mul_le_mul_left ct (Nat.pow_le_pow_left
        (Nat.add_le_add_right (hlen G) 1) dt)).trans (poly_expBound_le ct dt KL G))
    exact (Nat.add_le_add_left htf _).trans
      ((expBound_add K _ G).trans (expBound_mono (le_max_left _ _) G))
  · have hsf : Sf (g G) ≤ expBound (cs + (KL + 1) * ds) G :=
      (hcs (g G)).trans ((Nat.mul_le_mul_left cs (Nat.pow_le_pow_left
        (Nat.add_le_add_right (hlen G) 1) ds)).trans (poly_expBound_le cs ds KL G))
    exact (Nat.add_le_add_left hsf _).trans
      ((expBound_add K _ G).trans (expBound_mono (le_max_right _ _) G))

/-! ### `n^{O(d_G)}` Machine Composition via `IndexFold` and `ComputableInO.foldlWith` -/

private lemma enumCount_le_expBound (G : Cslib.Complexity.Graph) :
    let (((n, m), d), _) := extractSpineData G
    (if n ≤ 2 ∨ m ≤ 1 then 0 else powNat m d) ≤ expBound 1 G := by
  change (if G.distinctVertices.length ≤ 2 ∨ (execSpineVerts G).length ≤ 1 then 0 else
    powNat (execSpineVerts G).length
      (max 1 ((execSpineAdj G).countP fun row => decide (row.countP id = 1)))) ≤ expBound 1 G
  split_ifs with h
  · exact Nat.zero_le _
  · rw [powNat_eq]
    have hm_le : (execSpineVerts G).length ≤ (encGraph G).length := by
      have h1 : (execSpineVerts G).length ≤ G.distinctVertices.length := List.length_filter_le _ _
      have h2 := G.length_distinctVertices_le
      have h3 := G.length_vertices_le_encGraph
      omega
    have hd_le : max 1 ((execSpineAdj G).countP fun row => decide (row.countP id = 1)) ≤
        1 * (execSpineLeafCount G + 1) := by
      change max 1 (execSpineLeafCount G) ≤ 1 * (execSpineLeafCount G + 1)
      omega
    unfold expBound
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hd_le)

private lemma enumSubtrees_run_eq (m d : ℕ) (adj : List (List Bool)) (count : ℕ) :
    (IndexFold.run
      (fun p : ℕ × (((ℕ × ℕ) × List (List Bool)) × List (List Bool)) =>
        (p.2.1, enumSubtreesBody p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.1 p.2.2))
      count (((m, d), adj), [])).2 =
      (((m, d), adj),
        (IndexFold.run (fun p : ℕ × List (List Bool) => enumSubtreesBody m d adj p.1 p.2)
          count []).2) := by
  induction count with
  | zero => rfl
  | succ k ih =>
    simp only [IndexFold.run_succ, IndexFold.step, IndexFold.run_index, ih]

private lemma computableInO_enumSubtrees :
    ∃ K : ℕ, ComputableInO
      (fun G : Cslib.Complexity.Graph =>
        let (((n, m), d), (_, adj)) := extractSpineData G
        enumSubtrees n m d adj)
      encGraph (encList encBits) (expBound K) (expBound K) := by
  let encPar := encPair (encPair encUnary encUnary) (encList encBits)
  let encSt := encPair encPar (encList encBits)
  let count : Cslib.Complexity.Graph → ℕ := fun G =>
    let (((n, m), d), _) := extractSpineData G
    if n ≤ 2 ∨ m ≤ 1 then 0 else powNat m d
  let init : Cslib.Complexity.Graph → (((ℕ × ℕ) × List (List Bool)) × List (List Bool)) :=
    fun G => let (((_, m), d), (_, adj)) := extractSpineData G; (((m, d), adj), [])
  let body : ℕ × (((ℕ × ℕ) × List (List Bool)) × List (List Bool)) →
      (((ℕ × ℕ) × List (List Bool)) × List (List Bool)) :=
    fun p => (p.2.1, enumSubtreesBody p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.1 p.2.2)
  have hcount_pt : ComputableInPolyTime count encGraph encNat := by
    have htest : ComputableInPolyTime (fun sd : SpineData =>
        decide (sd.1.1.1 ≤ 2) || decide (sd.1.1.2 ≤ 1)) encSpineData encBool :=
      bool_or.comp ((polytime_decide_le_unary polytime_sd_n (const 2)).prod
        (polytime_decide_le_unary polytime_sd_m (const 1)))
    have hpow : ComputableInPolyTime (fun sd : SpineData => powNat sd.1.1.2 sd.1.2)
        encSpineData encNat :=
      polytime_powNat.comp (polytime_sd_m.prod polytime_sd_d)
    have hsd := (htest.ite (const 0) hpow).comp polytime_extractSpineData
    convert hsd using 1
    funext G
    dsimp only [count, Function.comp_def]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
  have hinit_pt : ComputableInPolyTime init encGraph encSt := by
    have hnil : ComputableInPolyTime (fun _ : SpineData => ([] : List (List Bool)))
        encSpineData (encList encBits) := const []
    have hsd := (((polytime_sd_m.prod polytime_sd_d).prod polytime_sd_adj).prod hnil).comp
      polytime_extractSpineData
    convert hsd using 1
    funext G; rfl
  obtain ⟨Tc, Sc, hTc, hSc, hco⟩ := hcount_pt.exists_computableInO
  obtain ⟨Ti, Si, hTi, hSi, hio⟩ := hinit_pt.exists_computableInO
  obtain ⟨Tb, Sb, hTb, hSb, hbo⟩ := polytime_enumSubtreesBody.exists_computableInO
  let cn : NativeCertificate count encGraph encNat := ⟨Tc, Sc, hco⟩
  let ci : NativeCertificate init encGraph encSt := ⟨Ti, Si, hio⟩
  let cb : NativeCertificate body (encPair encNat encSt) encSt := ⟨Tb, Sb, hbo⟩
  obtain ⟨cp, dp, hpar_len⟩ := (show ComputableInPolyTime (fun G => (init G).1) encGraph encPar from
    (fst encPar (encList encBits)).comp hinit_pt).polyBounded_length.exists_le
  obtain ⟨ctb, dtb, htb_le⟩ := hTb.exists_le
  obtain ⟨csb, dsb, hsb_le⟩ := hSb.exists_le
  obtain ⟨ctc, dtc, htc_le⟩ := hTc.exists_le
  obtain ⟨csc, dsc, hsc_le⟩ := hSc.exists_le
  obtain ⟨cti, dti, hti_le⟩ := hTi.exists_le
  obtain ⟨csi, dsi, hsi_le⟩ := hSi.exists_le
  let Kpar := cp + 2 * dp
  let KB := max (Kpar + 3) 3 + 1
  have hB : ∀ G j, j ≤ count G →
      (encSt (IndexFold.run body j (init G)).2).length ≤ expBound KB G := by
    intro G j hj
    have hinv : ∀ k, (IndexFold.run body k (init G)).2.1 = (init G).1 ∧
        (IndexFold.run body k (init G)).2.2.length ≤ k ∧
        ∀ S ∈ (IndexFold.run body k (init G)).2.2, S.length = (execSpineVerts G).length := by
      intro k
      induction k with
      | zero => exact ⟨rfl, by simp [init], by simp [init]⟩
      | succ k ih =>
        obtain ⟨h1, h2, h3⟩ := ih
        simp only [IndexFold.run_succ, IndexFold.step]
        have hbd : ∀ q, body q = (q.2.1, enumSubtreesBody q.2.1.1.1 q.2.1.1.2 q.2.1.2 q.1 q.2.2) :=
          fun _ => rfl
        rw [hbd, h1]
        refine ⟨rfl, ?_, ?_⟩
        · exact (enumSubtreesBody_length_le _ _ _ _ _).trans (by omega)
        · exact mem_enumSubtreesBody_length _ _ _ _ _ h3
    obtain ⟨hp1, hlen, hmask⟩ := hinv j
    rw [length_encPair, hp1]
    have hpar_b : (encPar (init G).1).length ≤ expBound Kpar G :=
      (hpar_len G).trans (poly_len_le_expBound cp dp G)
    have hm_le : (execSpineVerts G).length ≤ (encGraph G).length := by
      have h1 : (execSpineVerts G).length ≤ G.distinctVertices.length := List.length_filter_le _ _
      have h2 := G.length_distinctVertices_le
      have h3 := G.length_vertices_le_encGraph
      omega
    have hcnt_le : count G ≤ expBound 1 G := enumCount_le_expBound G
    have hacc_b : (encList encBits (IndexFold.run body j (init G)).2.2).length ≤ expBound 3 G := by
      have h1 := length_encList_le encBits (IndexFold.run body j (init G)).2.2
        (b := (encGraph G).length) fun S hS => by rw [encBits_apply, hmask S hS]; exact hm_le
      have h2 : 2 * (encGraph G).length + 1 ≤ expBound 2 G := by
        have hl := le_expBound_one G
        have := expBound_add 1 1 G
        simpa using
          (by omega : 2 * (encGraph G).length + 1 ≤ expBound 1 G + expBound 1 G).trans this
      exact h1.trans
        ((Nat.mul_le_mul (hlen.trans (hj.trans hcnt_le)) h2).trans (expBound_mul 1 2 G))
    have h2p : 2 * (encPar (init G).1).length + 1 ≤ expBound (Kpar + 3) G :=
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hpar_b) 1).trans
        (by simpa [Nat.add_comm, Nat.add_left_comm] using expBound_lin 2 1 Kpar G)
    exact (Nat.add_le_add h2p hacc_b).trans (expBound_add (Kpar + 3) 3 G)
  let Kst := max 4 KB + 1
  have hSt_le : ∀ G j, j ≤ count G →
      (encPair encNat encSt (IndexFold.run body j (init G))).length ≤ expBound Kst G := by
    intro G j hj
    have h1 := IndexFold.length_run_le body (init G) hj (hB G j hj)
    have hc : (encNat (count G)).length ≤ expBound 1 G :=
      (encNat_length_le_self _).trans (enumCount_le_expBound G)
    have h2c : 2 * (encNat (count G)).length + 1 ≤ expBound 4 G :=
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hc) 1).trans (expBound_lin 2 1 1 G)
    exact h1.trans ((Nat.add_le_add h2c le_rfl).trans (expBound_add 4 KB G))
  let KR := ctb + (Kst + 1) * dtb
  let KQ := csb + (Kst + 1) * dsb
  have hR : ∀ G j, j ≤ count G → cb.time (IndexFold.run body j (init G)) ≤ expBound KR G := by
    intro G j hj
    exact (htb_le _).trans ((Nat.mul_le_mul_left ctb
      (Nat.pow_le_pow_left (Nat.add_le_add_right (hSt_le G j hj) 1) dtb)).trans
      (poly_expBound_le ctb dtb Kst G))
  have hQ : ∀ G j, j ≤ count G → cb.space (IndexFold.run body j (init G)) ≤ expBound KQ G := by
    intro G j hj
    exact (hsb_le _).trans ((Nat.mul_le_mul_left csb
      (Nat.pow_le_pow_left (Nat.add_le_add_right (hSt_le G j hj) 1) dsb)).trans
      (poly_expBound_le csb dsb Kst G))
  have hrun := IndexFold.computableInO cn ci cb (expBound KR) (expBound KQ) (expBound KB) hR hQ hB
  have hproj := ComputableInO.snd' (ComputableInO.snd' hrun)
  have hproj_eq : ∀ G, (IndexFold.run body (count G) (init G)).2.2 =
      let (((n, m), d), (_, adj)) := extractSpineData G
      enumSubtrees n m d adj := by
    intro G
    exact congrArg Prod.snd (enumSubtrees_run_eq _ _ _ _)
  have hfinal := hproj.of_enc_eq fun G => congrArg (encList encBits) (hproj_eq G).symm
  let Km := max (max (max (ctc + 2 * dtc) (csc + 2 * dsc))
    (max (cti + 2 * dti) (csi + 2 * dsi))) (max (max KR KQ) (max KB 6))
  let Ktot := 28 + 2 * Km
  refine ⟨Ktot, hfinal.mono_le (fun G => ?_) (fun G => ?_)⟩
  · have htc : cn.time G ≤ expBound Km G := (htc_le G).trans ((poly_len_le_expBound ctc dtc G).trans
      (expBound_mono (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) G))
    have hti : ci.time G ≤ expBound Km G := (hti_le G).trans ((poly_len_le_expBound cti dti G).trans
      (expBound_mono
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) G))
    have hlenG : (encGraph G).length ≤ expBound Km G :=
      (by have := le_expBound_one G; omega : (encGraph G).length ≤ expBound 1 G).trans
        (expBound_mono (le_trans (by omega : 1 ≤ 6) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _)))) G)
    have hcnt : count G ≤ expBound Km G := (enumCount_le_expBound G).trans
      (expBound_mono (le_trans (by omega : 1 ≤ 6) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))) G)
    have hcnL : (encNat (count G)).length ≤ expBound 1 G :=
      (encNat_length_le_self _).trans (enumCount_le_expBound G)
    have hcnSq : ((encNat (count G)).length + 1) ^ 2 ≤ expBound Km G := by
      have h1 : (encNat (count G)).length + 1 ≤ expBound 3 G :=
        (Nat.add_le_add_right hcnL 1).trans (by simpa using expBound_lin 1 1 1 G)
      have h2 := (Nat.pow_le_pow_left h1 2).trans (expBound_pow 3 2 G)
      exact h2.trans (expBound_mono (le_trans (by omega : 3 * 2 ≤ 6)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) G)
    have hBR : expBound KB G ≤ expBound Km G := expBound_mono
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) G
    have hRR : expBound KR G ≤ expBound Km G := expBound_mono
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) G
    have hcnM : (encNat (count G)).length ≤ expBound Km G := hcnL.trans
      (expBound_mono (le_trans (by omega : 1 ≤ 6) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))) G)
    have hpos := expBound_pos Km G
    have hinner : (2 * (encNat (count G)).length + 1 + expBound KB G +
        ((encNat (count G)).length + 1) ^ 2 + expBound KR G) +
        (2 * (encNat (count G)).length + 1 + expBound KB G) +
        ((encNat (count G)).length + 1) ^ 2 ≤ 12 * expBound Km G := by omega
    have hprod : (count G + 1) * ((2 * (encNat (count G)).length + 1 + expBound KB G +
        ((encNat (count G)).length + 1) ^ 2 + expBound KR G) +
        (2 * (encNat (count G)).length + 1 + expBound KB G) +
        ((encNat (count G)).length + 1) ^ 2) ≤ (2 * expBound Km G) * (12 * expBound Km G) :=
      Nat.mul_le_mul (by omega) hinner
    have hmul : (2 * expBound Km G) * (12 * expBound Km G) ≤ 24 * expBound (Km + Km) G := by
      have hm := expBound_mul Km Km G
      have : (2 * expBound Km G) * (12 * expBound Km G) = 24 * (expBound Km G * expBound Km G) := by
        ring
      rw [this]; exact Nat.mul_le_mul_left 24 hm
    have hpre : cn.time G + ((encGraph G).length + ci.time G) ≤ 3 * expBound (Km + Km) G := by
      have : expBound Km G ≤ expBound (Km + Km) G := expBound_mono (by omega) G
      omega
    have hsum : cn.time G + ((encGraph G).length + ci.time G) +
        (count G + 1) * ((2 * (encNat (count G)).length + 1 + expBound KB G +
          ((encNat (count G)).length + 1) ^ 2 + expBound KR G) +
          (2 * (encNat (count G)).length + 1 + expBound KB G) +
          ((encNat (count G)).length + 1) ^ 2) ≤ 27 * expBound (Km + Km) G := by omega
    exact hsum.trans ((expBound_lin 27 0 (Km + Km) G).trans (expBound_mono (by omega) G))
  · have hsc : cn.space G ≤ expBound Km G :=
      (hsc_le G).trans ((poly_len_le_expBound csc dsc G).trans
        (expBound_mono
          (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) G))
    have hsi : ci.space G ≤ expBound Km G :=
      (hsi_le G).trans ((poly_len_le_expBound csi dsi G).trans
        (expBound_mono
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) G))
    have hlenG : (encGraph G).length ≤ expBound Km G :=
      (by have := le_expBound_one G; omega : (encGraph G).length ≤ expBound 1 G).trans
        (expBound_mono (le_trans (by omega : 1 ≤ 6) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _)))) G)
    have hcnM : (encNat (count G)).length ≤ expBound Km G :=
      ((encNat_length_le_self _).trans (enumCount_le_expBound G)).trans
        (expBound_mono (le_trans (by omega : 1 ≤ 6) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _)))) G)
    have hBR : expBound KB G ≤ expBound Km G := expBound_mono
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) G
    have hQR : expBound KQ G ≤ expBound Km G := expBound_mono
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) G
    have hpos := expBound_pos Km G
    have hsum : cn.space G + ((encGraph G).length + ci.space G) +
        (2 * (encNat (count G)).length + 1 + expBound KB G + ((encNat (count G)).length + 1) +
          expBound KQ G) +
        (2 * (encNat (count G)).length + 1 + expBound KB G) + (encNat (count G)).length ≤
        16 * expBound Km G := by omega
    exact hsum.trans ((expBound_lin 16 0 Km G).trans (expBound_mono (by omega) G))

private lemma ordered_bounds (G : Cslib.Complexity.Graph) :
    let (((n, m), d), (_, adj)) := extractSpineData G
    let ordered := bucketSortMasks m (enumSubtrees n m d adj)
    ordered.length ≤ expBound 1 G ∧
      (∀ S ∈ ordered, S.length = m) ∧
      (encList encBits ordered).length ≤ expBound 3 G := by
  set n := G.distinctVertices.length
  set m := (execSpineVerts G).length
  set adj := execSpineAdj G
  set d := max 1 (adj.countP fun row => decide (row.countP id = 1))
  set masks := enumSubtrees n m d adj
  change (bucketSortMasks m masks).length ≤ expBound 1 G ∧
    (∀ S ∈ bucketSortMasks m masks, S.length = m) ∧
    (encList encBits (bucketSortMasks m masks)).length ≤ expBound 3 G
  have hmasks_len : masks.length ≤ expBound 1 G ∧ ∀ S ∈ masks, S.length = m := by
    have hcnt : (if n ≤ 2 ∨ m ≤ 1 then 0 else powNat m d) ≤ expBound 1 G := enumCount_le_expBound G
    set stepFn : ℕ × List (List Bool) → List (List Bool) :=
      fun p => enumSubtreesBody m d adj p.1 p.2
    have hinv : ∀ k, (IndexFold.run stepFn k []).2.length ≤ k ∧
        ∀ S ∈ (IndexFold.run stepFn k []).2, S.length = m := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        obtain ⟨h1, h2⟩ := ih
        simp only [IndexFold.run_succ, IndexFold.step]
        exact ⟨(enumSubtreesBody_length_le _ _ _ _ _).trans (by omega),
          mem_enumSubtreesBody_length _ _ _ _ _ h2⟩
    obtain ⟨h1, h2⟩ := hinv (if n ≤ 2 ∨ m ≤ 1 then 0 else powNat m d)
    exact ⟨h1.trans hcnt, h2⟩
  have hord_mem : ∀ S ∈ bucketSortMasks m masks, S.length = m := fun S hS =>
    hmasks_len.2 S ((mem_bucketSortMasks_iff m masks S).mp hS).1
  have hord_len : (bucketSortMasks m masks).length ≤ masks.length :=
    bucketSortMasks_length_le m masks
  have hm_le : m ≤ (encGraph G).length := by
    have h1 : m ≤ G.distinctVertices.length := List.length_filter_le _ _
    have h2 := G.length_distinctVertices_le
    have h3 := G.length_vertices_le_encGraph
    omega
  have henc_le : (encList encBits (bucketSortMasks m masks)).length ≤ expBound 3 G := by
    have h1 := length_encList_le encBits (bucketSortMasks m masks) (b := (encGraph G).length)
      fun S hS => by rw [encBits_apply, hord_mem S hS]; exact hm_le
    have h2 : 2 * (encGraph G).length + 1 ≤ expBound 2 G := by
      have hl := le_expBound_one G
      have := expBound_add 1 1 G
      simpa using (by omega : 2 * (encGraph G).length + 1 ≤ expBound 1 G + expBound 1 G).trans this
    exact h1.trans ((Nat.mul_le_mul (hord_len.trans hmasks_len.1) h2).trans (expBound_mul 1 2 G))
  exact ⟨hord_len.trans hmasks_len.1, hord_mem, henc_le⟩

private lemma computableInO_ordered :
    ∃ K : ℕ, ComputableInO
      (fun G : Cslib.Complexity.Graph =>
        let (((n, m), d), (_, adj)) := extractSpineData G
        bucketSortMasks m (enumSubtrees n m d adj))
      encGraph (encList encBits) (expBound K) (expBound K) := by
  obtain ⟨K1, h1⟩ := computableInO_of_polyTime (show ComputableInPolyTime
    (fun G : Cslib.Complexity.Graph => (extractSpineData G).1.1.2) encGraph encUnary from
    ((snd encUnary encUnary).comp ((fst _ encUnary).comp (fst _ _))).comp polytime_extractSpineData)
  obtain ⟨K2, h2⟩ := computableInO_enumSubtrees
  let K := max K1 K2 + 1
  have hprod : ComputableInO
      (fun G : Cslib.Complexity.Graph =>
        let (((n, m), d), (_, adj)) := extractSpineData G
        (m, enumSubtrees n m d adj))
      encGraph (encPair encUnary (encList encBits)) (expBound K) (expBound K) :=
    (h1.prod h2).mono_le (fun G => expBound_add K1 K2 G) (fun G => expBound_add K1 K2 G)
  obtain ⟨K', h'⟩ := computableInO_comp_polyTime polytime_bucketSortMasks hprod
  exact ⟨K', h'.of_enc_eq fun G => rfl⟩

private lemma computableInO_dpFold
    (step : DPPar → List (List Bool × ℕ) → List Bool → List (List Bool × ℕ))
    (hstep_pt : ComputableInPolyTime (fun q : (DPPar × List (List Bool × ℕ)) × List Bool =>
      step q.1.1 q.1.2 q.2) (encPair (encPair encDPPar encTable) encBits) encTable)
    (hstep_inv : ∀ (par : DPPar) (tab : List (List Bool × ℕ)) (S : List Bool),
      ∃ v ≤ par.1.1 * par.1.1 * par.1.1 + 1, step par tab S = (S, v) :: tab) :
    ∃ K : ℕ, ComputableInO
      (fun G : Cslib.Complexity.Graph =>
        let (((n, m), d), (leafWts, adj)) := extractSpineData G
        let ordered := bucketSortMasks m (enumSubtrees n m d adj)
        ordered.foldl (step ((n, m), (leafWts, adj))) [])
      encGraph encTable (expBound K) (expBound K) := by
  let par : Cslib.Complexity.Graph → DPPar := fun G =>
    let (((n, m), _), (leafWts, adj)) := extractSpineData G
    ((n, m), (leafWts, adj))
  let ord : Cslib.Complexity.Graph → List (List Bool) := fun G =>
    let (((n, m), d), (_, adj)) := extractSpineData G
    bucketSortMasks m (enumSubtrees n m d adj)
  have hpar_pt : ComputableInPolyTime par encGraph encDPPar := by
    convert polytime_sd_dpPar.comp polytime_extractSpineData using 1
    funext G; rfl
  obtain ⟨Kp, hpar_o⟩ := computableInO_of_polyTime hpar_pt
  obtain ⟨Kl, hord_o⟩ := computableInO_ordered
  obtain ⟨Ki, hinit_o⟩ := computableInO_of_polyTime (const ([] : List (List Bool × ℕ)))
  obtain ⟨Ts, Ss, hTs, hSs, hstep_o⟩ := hstep_pt.exists_computableInO
  obtain ⟨cp, dp, hpar_len⟩ := hpar_pt.polyBounded_length.exists_le
  obtain ⟨ct, dt, ht_le⟩ := hTs.exists_le
  obtain ⟨cs, ds, hs_le⟩ := hSs.exists_le
  let Kpar := cp + 2 * dp
  let Ktab := 27
  have hstate : ∀ G i, i ≤ (ord G).length →
      (encTable (((ord G).take i).foldl (step (par G)) [])).length ≤ expBound Ktab G := by
    intro G i _
    obtain ⟨hord_len, hord_m, _⟩ := ordered_bounds G
    have hinv : ∀ (l : List (List Bool)) (tab : List (List Bool × ℕ)),
        (∀ S ∈ l, S.length = (execSpineVerts G).length) →
        (∀ kv ∈ tab, kv.1.length = (execSpineVerts G).length ∧
          kv.2 ≤ (par G).1.1 * (par G).1.1 * (par G).1.1 + 1) →
        (l.foldl (step (par G)) tab).length = tab.length + l.length ∧
          ∀ kv ∈ l.foldl (step (par G)) tab, kv.1.length = (execSpineVerts G).length ∧
            kv.2 ≤ (par G).1.1 * (par G).1.1 * (par G).1.1 + 1 := by
      intro l
      induction l with
      | nil => intro tab _ htab; exact ⟨by simp, htab⟩
      | cons S tl ih =>
        intro tab hl htab
        obtain ⟨v, hv, heq⟩ := hstep_inv (par G) tab S
        simp only [List.foldl_cons, heq, List.length_cons]
        have htab' : ∀ kv ∈ (S, v) :: tab, kv.1.length = (execSpineVerts G).length ∧
            kv.2 ≤ (par G).1.1 * (par G).1.1 * (par G).1.1 + 1 := by
          intro kv hkv
          rcases List.mem_cons.mp hkv with rfl | hkt
          · exact ⟨hl S List.mem_cons_self, hv⟩
          · exact htab kv hkt
        obtain ⟨h1, h2⟩ := ih ((S, v) :: tab)
          (fun U hU => hl U (List.mem_cons_of_mem S hU)) htab'
        simp only [List.length_cons] at h1
        exact ⟨by omega, h2⟩
    obtain ⟨hres_len, hres_kv⟩ := hinv ((ord G).take i) []
      (fun S hS => hord_m S (List.mem_of_mem_take hS)) (by simp)
    have hn_le : (par G).1.1 ≤ (encGraph G).length := by
      change G.distinctVertices.length ≤ (encGraph G).length
      exact G.length_distinctVertices_le
    have hm_le : (execSpineVerts G).length ≤ (encGraph G).length :=
      (List.length_filter_le _ _).trans hn_le
    have hkv_len : ∀ kv ∈ ((ord G).take i).foldl (step (par G)) [],
        (encPair encBits encNat kv).length ≤ 6 * (encGraph G).length + 6 := by
      intro kv hkv
      obtain ⟨h1, h2⟩ := hres_kv kv hkv
      rw [length_encPair, encBits_apply, h1]
      have hv_sz : (encNat kv.2).length ≤ 3 * (encGraph G).length + 4 := by
        have hcube : kv.2 ≤ ((encGraph G).length + 1) ^ 3 := by
          have : (par G).1.1 ^ 3 = (par G).1.1 * (par G).1.1 * (par G).1.1 := by ring
          have hpow := Nat.pow_le_pow_left hn_le 3
          have h1' : (encGraph G).length ^ 3 + 1 ≤ ((encGraph G).length + 1) ^ 3 := by
            have : ((encGraph G).length + 1) ^ 3 =
                (encGraph G).length ^ 3 + 3 * (encGraph G).length ^ 2 +
                3 * (encGraph G).length + 1 := by ring
            omega
          omega
        change kv.2.bits.length ≤ _
        rw [Nat.size_eq_bits_len]
        have hs1 := Nat.size_le_size hcube
        have hs2 := Nat.size_pow_le ((encGraph G).length + 1) 3
        have hs3 : ((encGraph G).length + 1).size ≤ (encGraph G).length + 1 := by
          rw [Nat.size_le]; exact Nat.lt_two_pow_self
        omega
      omega
    have htab_enc := length_encList_le (encPair encBits encNat) _ hkv_len
    have hlen_le : (((ord G).take i).foldl (step (par G)) []).length ≤ expBound 1 G := by
      rw [hres_len, List.length_nil, zero_add, List.length_take]
      exact (Nat.min_le_right _ _).trans hord_len
    have hrow_b : 2 * (6 * (encGraph G).length + 6) + 1 ≤ expBound 26 G := by
      have hl := le_expBound_one G
      have h1 : 2 * (6 * (encGraph G).length + 6) + 1 ≤ 12 * expBound 1 G + 13 := by omega
      exact h1.trans (expBound_lin 12 13 1 G)
    exact htab_enc.trans ((Nat.mul_le_mul hlen_le hrow_b).trans (expBound_mul 1 26 G))
  let Karg := 10 + max Kpar Ktab
  have harg_le : ∀ G i (hi : i < (ord G).length),
      (encPair (encPair encDPPar encTable) encBits
        ((par G, ((ord G).take i).foldl (step (par G)) []), (ord G)[i])).length ≤
        expBound Karg G := by
    intro G i hi
    obtain ⟨_, hord_m, _⟩ := ordered_bounds G
    have hpar_b : (encDPPar (par G)).length ≤ expBound Kpar G :=
      (hpar_len G).trans (poly_len_le_expBound cp dp G)
    have hst_b := hstate G i hi.le
    have hmem_len : (encBits ((ord G)[i]'hi)).length ≤ expBound 1 G := by
      rw [encBits_apply, hord_m _ (List.getElem_mem hi)]
      have h1 : (execSpineVerts G).length ≤ (encGraph G).length :=
        (List.length_filter_le _ _).trans G.length_distinctVertices_le
      have hl := le_expBound_one G
      omega
    have hm1 : expBound Kpar G ≤ expBound (max Kpar Ktab) G := expBound_mono (le_max_left _ _) G
    have hm2 : expBound Ktab G ≤ expBound (max Kpar Ktab) G := expBound_mono (le_max_right _ _) G
    have hm3 : expBound 1 G ≤ expBound (max Kpar Ktab) G :=
      expBound_mono (le_trans (by omega : 1 ≤ Ktab) (le_max_right _ _)) G
    rw [length_encPair, length_encPair]
    dsimp only
    have hlin : 2 * (2 * (encDPPar (par G)).length + 1 +
        (encTable (((ord G).take i).foldl (step (par G)) [])).length) + 1 +
        (encBits ((ord G)[i]'hi)).length ≤ 7 * expBound (max Kpar Ktab) G + 3 := by omega
    exact hlin.trans (expBound_lin 7 3 (max Kpar Ktab) G)
  let KR := ct + (Karg + 1) * dt
  let KQ := cs + (Karg + 1) * ds
  have hfold := ComputableInO.foldlWith (encA := encBits) (encL := encList encBits)
    (encB := encTable) (encP := encDPPar) hpar_o hord_o hinit_o hstep_o
    (R := expBound KR) (Q := expBound KQ) (B := expBound Ktab)
    (fun G i hi => (ht_le _).trans ((Nat.mul_le_mul_left ct
      (Nat.pow_le_pow_left (Nat.add_le_add_right (harg_le G i hi) 1) dt)).trans
      (poly_expBound_le ct dt Karg G)))
    (fun G i hi => (hs_le _).trans ((Nat.mul_le_mul_left cs
      (Nat.pow_le_pow_left (Nat.add_le_add_right (harg_le G i hi) 1) ds)).trans
      (poly_expBound_le cs ds Karg G)))
    hstate
  let Km := max (max (max Kp Kl) Ki) (max (max KR KQ) (max Kpar Ktab))
  refine ⟨11 + 2 * Km, hfold.mono_le (fun G => ?_) (fun G => ?_)⟩
  · obtain ⟨hord_len, _, hord_enc⟩ := ordered_bounds G
    change (ord G).length ≤ expBound 1 G at hord_len
    change (encList encBits (ord G)).length ≤ expBound 3 G at hord_enc
    have hpar_b : (encDPPar (par G)).length ≤ expBound Km G :=
      ((hpar_len G).trans (poly_len_le_expBound cp dp G)).trans
        (expBound_mono (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_max_right _ _))) G)
    have hKp : expBound Kp G ≤ expBound Km G := expBound_mono
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) G
    have hKl : expBound Kl G ≤ expBound Km G := expBound_mono
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) G
    have hKi : expBound Ki G ≤ expBound Km G := expBound_mono
      (le_trans (le_max_right _ _) (le_max_left _ _)) G
    have hKR : expBound KR G ≤ expBound Km G := expBound_mono
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) G
    have hKt : expBound Ktab G ≤ expBound Km G := expBound_mono
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) G
    have h1m : expBound 1 G ≤ expBound Km G :=
      (expBound_mono (by omega : 1 ≤ Ktab) G).trans hKt
    have h3m : expBound 3 G ≤ expBound Km G :=
      (expBound_mono (by omega : 3 ≤ Ktab) G).trans hKt
    have hpos := expBound_pos Km G
    have hprod : ((ord G).length + 1) *
        (expBound KR G + expBound Ktab G + (encDPPar (par G)).length +
          (encList encBits (ord G)).length) ≤
        (2 * expBound Km G) * (4 * expBound Km G) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hmul : (2 * expBound Km G) * (4 * expBound Km G) ≤ 8 * expBound (Km + Km) G := by
      have hm := expBound_mul Km Km G
      have : (2 * expBound Km G) * (4 * expBound Km G) = 8 * (expBound Km G * expBound Km G) := by
        ring
      rw [this]; exact Nat.mul_le_mul_left 8 hm
    have hpre : expBound Kp G + expBound Kl G + expBound Ki G ≤ 3 * expBound (Km + Km) G := by
      have : expBound Km G ≤ expBound (Km + Km) G := expBound_mono (by omega) G
      omega
    exact (by omega : expBound Kp G + expBound Kl G + expBound Ki G +
      ((ord G).length + 1) * (expBound KR G + expBound Ktab G + (encDPPar (par G)).length +
        (encList encBits (ord G)).length) ≤ 11 * expBound (Km + Km) G).trans
      ((expBound_lin 11 0 (Km + Km) G).trans (expBound_mono (by omega) G))
  · obtain ⟨_, _, hord_enc⟩ := ordered_bounds G
    change (encList encBits (ord G)).length ≤ expBound 3 G at hord_enc
    have hpar_b : (encDPPar (par G)).length ≤ expBound Km G :=
      ((hpar_len G).trans (poly_len_le_expBound cp dp G)).trans
        (expBound_mono (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_max_right _ _))) G)
    have hKp : expBound Kp G ≤ expBound Km G := expBound_mono
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) G
    have hKl : expBound Kl G ≤ expBound Km G := expBound_mono
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) G
    have hKi : expBound Ki G ≤ expBound Km G := expBound_mono
      (le_trans (le_max_right _ _) (le_max_left _ _)) G
    have hKQ : expBound KQ G ≤ expBound Km G := expBound_mono
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) G
    have hKt : expBound Ktab G ≤ expBound Km G := expBound_mono
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) G
    have h3m : expBound 3 G ≤ expBound Km G :=
      (expBound_mono (by omega : 3 ≤ Ktab) G).trans hKt
    exact (by omega : expBound Kp G + expBound Kl G + expBound Ki G + expBound KQ G +
      expBound Ktab G + (encDPPar (par G)).length + (encList encBits (ord G)).length ≤
      7 * expBound Km G).trans ((expBound_lin 7 0 Km G).trans (expBound_mono (by omega) G))

/-! ### Full `n^{O(d_G)}` Multi-Tape TM Complexity for `DC-value` and `VPT-sum` -/

/-- `solveBoundedSpineDC` runs on a single fixed multi-tape Turing machine in time and space
`O(((encGraph G).length + 2) ^ (K * (execSpineLeafCount G + 1)))`, and computes `dcValue G.induced`
on every finite tree `G`. -/
theorem dcValue_boundedSpineTree_time :
    ∃ K : ℕ,
      ComputableInO solveBoundedSpineDC encGraph encNat
        (fun G => ((encGraph G).length + 2) ^ (K * (execSpineLeafCount G + 1)))
        (fun G => ((encGraph G).length + 2) ^ (K * (execSpineLeafCount G + 1))) ∧
      ∀ G : Cslib.Complexity.Graph, G.induced.IsTree →
        solveBoundedSpineDC G = dcValue G.induced := by
  have htest_pt : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        decide ((extractSpineData G).1.1.1 ≤ 2) || decide ((extractSpineData G).1.1.2 ≤ 1))
      encGraph encBool :=
    (bool_or.comp ((polytime_decide_le_unary polytime_sd_n (const 2)).prod
      (polytime_decide_le_unary polytime_sd_m (const 1)))).comp polytime_extractSpineData
  have hbase_pt : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        let n := (extractSpineData G).1.1.1
        if decide (n ≤ 1) then 0 else n * (n + 1) / 2 - 1)
      encGraph encNat := by
    have hn_b : ComputableInPolyTime (fun sd : SpineData => sd.1.1.1) encSpineData encNat :=
      unary_to_binary.comp polytime_sd_n
    have hcond := polytime_decide_le_unary polytime_sd_n (const 1)
    have hform := binary_sub' (binary_div' (binary_mul' hn_b (binary_add' hn_b (const 1)))
      (const 2)) (const 1)
    exact (hcond.ite (const 0) hform).comp polytime_extractSpineData
  have hrep_pt : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph => List.replicate (extractSpineData G).1.1.2 true)
      encGraph encBits :=
    ((bits_encList_polyTime encBool).2.comp
      (ComputableInPolyTime.replicate polytime_sd_m (const true))).comp polytime_extractSpineData
  obtain ⟨Kt, htest_o⟩ := computableInO_of_polyTime htest_pt
  obtain ⟨Kb, hbase_o⟩ := computableInO_of_polyTime hbase_pt
  obtain ⟨Kr, hrep_o⟩ := computableInO_of_polyTime hrep_pt
  obtain ⟨Kdp, hdp_o⟩ := computableInO_dpFold
    (fun par tab S => dpStepDC par.1.1 par.1.2 par.2.1 par.2.2 tab S)
    polytime_dpStepDC
    (fun par tab S => ⟨_, min_le_right _ _, rfl⟩)
  have hpair_o : ComputableInO
      (fun G : Cslib.Complexity.Graph =>
        let (((n, m), d), (leafWts, adj)) := extractSpineData G
        let ordered := bucketSortMasks m (enumSubtrees n m d adj)
        (ordered.foldl (dpStepDC n m leafWts adj) [], List.replicate m true))
      encGraph (encPair encTable encBits) (expBound (max Kdp Kr + 1)) (expBound (max Kdp Kr + 1)) :=
    (hdp_o.prod hrep_o).mono_le (fun G => expBound_add Kdp Kr G) (fun G => expBound_add Kdp Kr G)
  obtain ⟨Klu, hlu_o⟩ := computableInO_comp_polyTime polytime_tableLookup hpair_o
  let K := max Kt (max Kb Klu) + 1
  have hite := (htest_o.ite hbase_o hlu_o).mono_le
    (fun G => by
      have h1 : (if (decide ((extractSpineData G).1.1.1 ≤ 2) ||
          decide ((extractSpineData G).1.1.2 ≤ 1)) = true then expBound Kb G else expBound Klu G) ≤
          expBound (max Kb Klu) G := by
        split_ifs
        · exact expBound_mono (le_max_left _ _) G
        · exact expBound_mono (le_max_right _ _) G
      exact (Nat.add_le_add_left h1 _).trans (expBound_add Kt (max Kb Klu) G))
    (fun G => by
      have h1 : (if (decide ((extractSpineData G).1.1.1 ≤ 2) ||
          decide ((extractSpineData G).1.1.2 ≤ 1)) = true then expBound Kb G else expBound Klu G) ≤
          expBound (max Kb Klu) G := by
        split_ifs
        · exact expBound_mono (le_max_left _ _) G
        · exact expBound_mono (le_max_right _ _) G
      exact (Nat.add_le_add_left h1 _).trans (expBound_add Kt (max Kb Klu) G))
  refine ⟨K, hite.of_enc_eq (fun G => congrArg encNat ?_), fun G hT => solveBoundedSpineDC_eq hT⟩
  change (if (extractSpineData G).1.1.1 ≤ 2 ∨ (extractSpineData G).1.1.2 ≤ 1 then _ else _) =
    (if (decide ((extractSpineData G).1.1.1 ≤ 2) ||
      decide ((extractSpineData G).1.1.2 ≤ 1)) = true then _ else _)
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  rfl

/-- `solveBoundedSpineVPT` runs on a single fixed multi-tape Turing machine in time and space
`O(((encGraph G).length + 2) ^ (K * (execSpineLeafCount G + 1)))`, and computes `vptSum G.induced`
on every finite tree `G`. -/
theorem vptSum_boundedSpineTree_time :
    ∃ K : ℕ,
      ComputableInO solveBoundedSpineVPT encGraph encNat
        (fun G => ((encGraph G).length + 2) ^ (K * (execSpineLeafCount G + 1)))
        (fun G => ((encGraph G).length + 2) ^ (K * (execSpineLeafCount G + 1))) ∧
      ∀ G : Cslib.Complexity.Graph, G.induced.IsTree →
        solveBoundedSpineVPT G = vptSum G.induced := by
  have htest_pt : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        decide ((extractSpineData G).1.1.1 ≤ 2) || decide ((extractSpineData G).1.1.2 ≤ 1))
      encGraph encBool :=
    (bool_or.comp ((polytime_decide_le_unary polytime_sd_n (const 2)).prod
      (polytime_decide_le_unary polytime_sd_m (const 1)))).comp polytime_extractSpineData
  have hbase_pt : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        let n := (extractSpineData G).1.1.1
        if decide (n ≤ 1) then n else 2 * n - 1)
      encGraph encNat := by
    have hn_b : ComputableInPolyTime (fun sd : SpineData => sd.1.1.1) encSpineData encNat :=
      unary_to_binary.comp polytime_sd_n
    have hcond := polytime_decide_le_unary polytime_sd_n (const 1)
    have hform := binary_sub' (binary_mul' (const 2) hn_b) (const 1)
    exact (hcond.ite hn_b hform).comp polytime_extractSpineData
  have hrep_pt : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph => List.replicate (extractSpineData G).1.1.2 true)
      encGraph encBits :=
    ((bits_encList_polyTime encBool).2.comp
      (ComputableInPolyTime.replicate polytime_sd_m (const true))).comp polytime_extractSpineData
  obtain ⟨Kt, htest_o⟩ := computableInO_of_polyTime htest_pt
  obtain ⟨Kb, hbase_o⟩ := computableInO_of_polyTime hbase_pt
  obtain ⟨Kr, hrep_o⟩ := computableInO_of_polyTime hrep_pt
  obtain ⟨Kdp, hdp_o⟩ := computableInO_dpFold
    (fun par tab S => dpStepVPT par.1.1 par.1.2 par.2.1 par.2.2 tab S)
    polytime_dpStepVPT
    (fun par tab S => ⟨_, (min_le_right _ _).trans (by
      rcases Nat.eq_zero_or_pos par.1.1 with h0 | hp
      · simp [h0]
      · have : par.1.1 * par.1.1 * 1 ≤ par.1.1 * par.1.1 * par.1.1 := Nat.mul_le_mul_left _ hp
        omega), rfl⟩)
  have hpair_o : ComputableInO
      (fun G : Cslib.Complexity.Graph =>
        let (((n, m), d), (leafWts, adj)) := extractSpineData G
        let ordered := bucketSortMasks m (enumSubtrees n m d adj)
        (ordered.foldl (dpStepVPT n m leafWts adj) [], List.replicate m true))
      encGraph (encPair encTable encBits) (expBound (max Kdp Kr + 1)) (expBound (max Kdp Kr + 1)) :=
    (hdp_o.prod hrep_o).mono_le (fun G => expBound_add Kdp Kr G) (fun G => expBound_add Kdp Kr G)
  obtain ⟨Klu, hlu_o⟩ := computableInO_comp_polyTime polytime_tableLookup hpair_o
  let K := max Kt (max Kb Klu) + 1
  have hite := (htest_o.ite hbase_o hlu_o).mono_le
    (fun G => by
      have h1 : (if (decide ((extractSpineData G).1.1.1 ≤ 2) ||
          decide ((extractSpineData G).1.1.2 ≤ 1)) = true then expBound Kb G else expBound Klu G) ≤
          expBound (max Kb Klu) G := by
        split_ifs
        · exact expBound_mono (le_max_left _ _) G
        · exact expBound_mono (le_max_right _ _) G
      exact (Nat.add_le_add_left h1 _).trans (expBound_add Kt (max Kb Klu) G))
    (fun G => by
      have h1 : (if (decide ((extractSpineData G).1.1.1 ≤ 2) ||
          decide ((extractSpineData G).1.1.2 ≤ 1)) = true then expBound Kb G else expBound Klu G) ≤
          expBound (max Kb Klu) G := by
        split_ifs
        · exact expBound_mono (le_max_left _ _) G
        · exact expBound_mono (le_max_right _ _) G
      exact (Nat.add_le_add_left h1 _).trans (expBound_add Kt (max Kb Klu) G))
  refine ⟨K, hite.of_enc_eq (fun G => congrArg encNat ?_), fun G hT => solveBoundedSpineVPT_eq hT⟩
  change (if (extractSpineData G).1.1.1 ≤ 2 ∨ (extractSpineData G).1.1.2 ≤ 1 then _ else _) =
    (if (decide ((extractSpineData G).1.1.1 ≤ 2) ||
      decide ((extractSpineData G).1.1.2 ≤ 1)) = true then _ else _)
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  rfl

/-! ### Canonical Graph Encoding and Theorem `thm:boundedspinetree` (`main.tex:576-595`) -/

private lemma spineLeafCount_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (iso : G ≃g H) :
    spineLeafCount G = spineLeafCount H := by
  classical
  rw [spineLeafCount_eq_card, spineLeafCount_eq_card]
  have hdeg : ∀ v : V, H.degree (iso v) = G.degree v := fun v => by
    have hnb : H.neighborFinset (iso v) = (G.neighborFinset v).map iso.toEquiv.toEmbedding := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · intro hadj
        refine ⟨iso.symm w, ?_, iso.apply_symm_apply w⟩
        rw [← iso.map_rel_iff, iso.apply_symm_apply]
        exact hadj
      · rintro ⟨u, hu, rfl⟩
        exact iso.map_rel_iff.mpr hu
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
      hnb, Finset.card_map]
  have hmem_sp : ∀ v : V, iso v ∈ spineVertices H ↔ v ∈ spineVertices G := fun v => by
    simp only [mem_spineVertices_iff, mem_treeLeaves_iff, hdeg]
  let spIso : spineTree G ≃g spineTree H :=
    { toFun := fun v => ⟨iso v.1, (hmem_sp v.1).mpr v.2⟩
      invFun := fun w => ⟨iso.symm w.1, by
        have h := (hmem_sp (iso.symm w.1)).mp
        rw [iso.apply_symm_apply] at h
        exact h w.2⟩
      left_inv := fun v => Subtype.ext (iso.symm_apply_apply v.1)
      right_inv := fun w => Subtype.ext (iso.apply_symm_apply w.1)
      map_rel_iff' := fun {u v} => by
        simp only [Equiv.coe_fn_mk, spineTree_adj]
        exact iso.map_rel_iff }
  have hsp_deg : ∀ v : {x : V // x ∈ spineVertices G},
      (spineTree H).degree (spIso v) = (spineTree G).degree v := fun v => by
    have hnb : (spineTree H).neighborFinset (spIso v) =
        ((spineTree G).neighborFinset v).map spIso.toEquiv.toEmbedding := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · intro hadj
        refine ⟨spIso.symm w, ?_, spIso.apply_symm_apply w⟩
        rw [← spIso.map_rel_iff, spIso.apply_symm_apply]
        exact hadj
      · rintro ⟨u, hu, rfl⟩
        exact spIso.map_rel_iff.mpr hu
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
      hnb, Finset.card_map]
  have hleaves : treeLeaves (spineTree H) =
      (treeLeaves (spineTree G)).map spIso.toEquiv.toEmbedding := by
    ext w
    simp only [mem_treeLeaves_iff, Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · intro hw
      refine ⟨spIso.symm w, ?_, spIso.apply_symm_apply w⟩
      have h := hsp_deg (spIso.symm w)
      rw [spIso.apply_symm_apply] at h
      omega
    · rintro ⟨u, hu, rfl⟩
      rw [show spIso.toEquiv u = spIso u from rfl, hsp_deg u]
      exact hu
  rw [hleaves, Finset.card_map]

/-- Every finite simple graph `T` on `n = Fintype.card V` vertices admits an explicit
`Cslib.Complexity.Graph` encoding `G` isomorphic to `T` of bit-length at most `20 * (n + 1) ^ 3`.
-/
theorem exists_graphEncoding_of_simpleGraph {V : Type u} [Fintype V] (T : SimpleGraph V) :
    ∃ G : Cslib.Complexity.Graph,
      Nonempty (G.induced ≃g T) ∧
      (encGraph G).length ≤ 20 * (Fintype.card V + 1) ^ 3 := by
  classical
  set n := Fintype.card V
  obtain ⟨e⟩ := Fintype.truncEquivFin V
  let verts : List ℕ := List.range n
  let edges : List (ℕ × ℕ) :=
    (List.range n).flatMap fun i =>
      (List.range n).filterMap fun j =>
        if h : i < n ∧ j < n then
          if T.Adj (e.symm ⟨i, h.1⟩) (e.symm ⟨j, h.2⟩) then some (i, j) else none
        else none
  let G : Cslib.Complexity.Graph := ⟨verts, edges⟩
  have hmem_edges : ∀ {i j : ℕ} (hi : i < n) (hj : j < n),
      (i, j) ∈ edges ↔ T.Adj (e.symm ⟨i, hi⟩) (e.symm ⟨j, hj⟩) := by
    intro i j hi hj
    simp only [edges, List.mem_flatMap, List.mem_range, List.mem_filterMap]
    constructor
    · rintro ⟨a, ha, b, hb, hsome⟩
      simp only [ha, hb, and_self, ↓reduceDIte] at hsome
      split_ifs at hsome with hadj
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome)
      exact hadj
    · intro hadj
      refine ⟨i, hi, j, hj, ?_⟩
      simp only [hi, hj, and_self, ↓reduceDIte, hadj, ↓reduceIte]
  let iso : G.induced ≃g T :=
    { toFun := fun v => e.symm ⟨v.1, List.mem_range.mp v.2⟩
      invFun := fun x => ⟨(e x).1, List.mem_range.mpr (e x).2⟩
      left_inv := fun v => Subtype.ext (by simp)
      right_inv := fun x => by simp
      map_rel_iff' := fun {u v} => by
        have hu : u.1 < n := List.mem_range.mp u.2
        have hv : v.1 < n := List.mem_range.mp v.2
        simp only [Equiv.coe_fn_mk, Graph.induced_adj, Graph.toSimpleGraph_adj]
        change T.Adj (e.symm ⟨u.1, hu⟩) (e.symm ⟨v.1, hv⟩) ↔
          u.1 ≠ v.1 ∧ ((u.1, v.1) ∈ edges ∨ (v.1, u.1) ∈ edges)
        rw [hmem_edges hu hv, hmem_edges hv hu]
        constructor
        · intro hadj
          refine ⟨fun h => ?_, Or.inl hadj⟩
          have hfin : (⟨u.1, hu⟩ : Fin n) = ⟨v.1, hv⟩ := Fin.ext h
          exact T.ne_of_adj hadj (congrArg e.symm hfin)
        · rintro ⟨_, h | h⟩
          · exact h
          · exact h.symm }
  refine ⟨G, ⟨iso⟩, ?_⟩
  have hv_le : (encList encNat verts).length ≤ n * (2 * n + 1) := by
    have h1 := length_encList_le encNat verts (b := n) fun v hv =>
      (encNat_length_le_self v).trans (List.mem_range.mp hv).le
    simpa [verts] using h1
  have hedges_len : edges.length ≤ n * n := by
    have hsub : ∀ i, ((List.range n).filterMap fun j =>
        if h : i < n ∧ j < n then
          if T.Adj (e.symm ⟨i, h.1⟩) (e.symm ⟨j, h.2⟩) then some (i, j) else none
        else none).length ≤ n := fun i =>
      (List.length_filterMap_le _ _).trans (by simp)
    have hflat : ∀ (l : List ℕ),
        (l.flatMap fun i => (List.range n).filterMap fun j =>
          if h : i < n ∧ j < n then
            if T.Adj (e.symm ⟨i, h.1⟩) (e.symm ⟨j, h.2⟩) then some (i, j) else none
          else none).length ≤ l.length * n := by
      intro l
      induction l with
      | nil => simp
      | cons a tl ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have := hsub a
        nlinarith
    simpa [edges] using hflat (List.range n)
  have he_le : (encList (encPair encNat encNat) edges).length ≤ n * n * (6 * n + 3) := by
    have h1 := length_encList_le (encPair encNat encNat) edges (b := 3 * n + 1) fun p hp => by
      rcases p with ⟨i, j⟩
      simp only [edges, List.mem_flatMap, List.mem_range, List.mem_filterMap] at hp
      rcases hp with ⟨a, ha, b, hb, hsome⟩
      simp only [ha, hb, and_self, ↓reduceDIte] at hsome
      split_ifs at hsome
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome)
      rw [length_encPair]
      dsimp only
      have ha' := (encNat_length_le_self a).trans ha.le
      have hb' := (encNat_length_le_self b).trans hb.le
      omega
    refine h1.trans ?_
    have : 2 * (3 * n + 1) + 1 = 6 * n + 3 := by omega
    rw [this]
    exact Nat.mul_le_mul_right _ hedges_len
  rw [encGraph_apply, length_encPair]
  dsimp only [G]
  have hpoly : 2 * (n * (2 * n + 1)) + 1 + n * n * (6 * n + 3) ≤ 20 * (n + 1) ^ 3 := by
    have : 20 * (n + 1) ^ 3 = 20 * n ^ 3 + 60 * n ^ 2 + 60 * n + 20 := by ring
    have : 2 * (n * (2 * n + 1)) + 1 + n * n * (6 * n + 3) =
        6 * n ^ 3 + 7 * n ^ 2 + 2 * n + 1 := by ring
    omega
  omega

/-- **Theorem `thm:boundedspinetree`** (`main.tex:576-595`): there exist a single fixed constant `K`
and single fixed multi-tape Turing machines (`solveBoundedSpineDC` and `solveBoundedSpineVPT`)
computing `DC-value(G)` and `VPT-sum(G)` in `n^{O(d_G)}` time: for every finite tree `T` on `V`,
there is an encoding `G : Cslib.Complexity.Graph` isomorphic to `T` on which both machines output
`dcValue T` and `vptSum T` respectively and their time/space bound is at most
`(Fintype.card V + 2) ^ (K * (spineLeafCount T + 1))`. -/
theorem dcValue_vptSum_boundedSpineTree :
    ∃ (K K' : ℕ),
      ComputableInO solveBoundedSpineDC encGraph encNat
        (fun G => ((encGraph G).length + 2) ^ (K * (execSpineLeafCount G + 1)))
        (fun G => ((encGraph G).length + 2) ^ (K * (execSpineLeafCount G + 1))) ∧
      ComputableInO solveBoundedSpineVPT encGraph encNat
        (fun G => ((encGraph G).length + 2) ^ (K * (execSpineLeafCount G + 1)))
        (fun G => ((encGraph G).length + 2) ^ (K * (execSpineLeafCount G + 1))) ∧
      ∀ {V : Type u} [Fintype V] (T : SimpleGraph V),
        T.IsTree →
        ∃ G : Cslib.Complexity.Graph,
          Nonempty (G.induced ≃g T) ∧
          solveBoundedSpineDC G = dcValue T ∧
          solveBoundedSpineVPT G = vptSum T ∧
          ((encGraph G).length + 2) ^ (K * (execSpineLeafCount G + 1)) ≤
            (Fintype.card V + 2) ^ (K' * (spineLeafCount T + 1)) := by
  obtain ⟨K1, hDC_o, hDC_eq⟩ := dcValue_boundedSpineTree_time
  obtain ⟨K2, hVPT_o, hVPT_eq⟩ := vptSum_boundedSpineTree_time
  let K := max K1 K2
  refine ⟨K, 8 * K,
    hDC_o.mono_le (fun G => expBound_mono (le_max_left _ _) G)
      (fun G => expBound_mono (le_max_left _ _) G),
    hVPT_o.mono_le (fun G => expBound_mono (le_max_right _ _) G)
      (fun G => expBound_mono (le_max_right _ _) G), ?_⟩
  intro V _ T hTree
  obtain ⟨G, ⟨iso⟩, hlen⟩ := exists_graphEncoding_of_simpleGraph T
  have hGTree : G.induced.IsTree :=
    ⟨{ preconnected := fun u v => by
          simpa [iso.symm_apply_apply] using (hTree.connected (iso u) (iso v)).map iso.symm.toHom
       nonempty := ⟨iso.symm hTree.connected.nonempty.some⟩ },
     fun v p hp => hTree.isAcyclic (p.map iso.toHom) (hp.map iso.injective)⟩
  refine ⟨G, ⟨iso⟩, ?_, ?_, ?_⟩
  · rw [hDC_eq G hGTree, dcValue_iso iso]
  · rw [hVPT_eq G hGTree, vptSum_iso iso]
  · rw [execSpineLeafCount_eq_of_isTree hGTree, spineLeafCount_iso iso]
    set n := Fintype.card V
    have hbase : (encGraph G).length + 2 ≤ (n + 2) ^ 8 := by
      have h1 : (encGraph G).length + 2 ≤ 22 * (n + 2) ^ 3 := by
        have hpow : (n + 1) ^ 3 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
        have hpos : 1 ≤ (n + 2) ^ 3 := Nat.one_le_pow 3 _ (by omega)
        omega
      have h2 : 22 ≤ (n + 2) ^ 5 := by
        have : 2 ^ 5 ≤ (n + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
        omega
      calc (encGraph G).length + 2
          ≤ 22 * (n + 2) ^ 3 := h1
        _ ≤ (n + 2) ^ 5 * (n + 2) ^ 3 := Nat.mul_le_mul_right _ h2
        _ = (n + 2) ^ 8 := by rw [← pow_add]
    calc ((encGraph G).length + 2) ^ (K * (spineLeafCount T + 1))
        ≤ ((n + 2) ^ 8) ^ (K * (spineLeafCount T + 1)) := Nat.pow_le_pow_left hbase _
      _ = (n + 2) ^ (8 * K * (spineLeafCount T + 1)) := by
        rw [← pow_mul]
        congr 1
        ring

end Papers.arxiv_2105_12093
