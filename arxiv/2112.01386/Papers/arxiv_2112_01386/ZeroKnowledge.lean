module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Chailloux, Yann Barsamian,
   "Relativistic zero-knowledge protocol for NP over the internet unconditionally secure against
   quantum adversaries", arXiv:2112.01386, https://arxiv.org/abs/2112.01386. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.Product
public import Papers.arxiv_2112_01386.Defs
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring

/-!
# Perfect Completeness and Perfect Zero-Knowledge of the Relativistic Stern Protocol

This module proves the perfect completeness and perfect zero-knowledge properties of the
1-round relativistic zero-knowledge protocol for Syndrome Decoding (`Figure 1`, `Theorem 1`,
`Appendix B`, `Appendix C`, `main.tex:578-604`, `743-769`) as well as preservation of perfect
zero-knowledge under `R`-round sequential repetition (`Section 4`, `Theorem 2`, `main.tex:691`,
`769`).

## Main definitions

* `Papers.arxiv_2112_01386.WeightSphere`: binary vectors of fixed Hamming weight `w`.
* `Papers.arxiv_2112_01386.honestTranscript`, `honestAdaptiveTranscript`:
  the exact transcript distribution (`PMF`) produced by honest provers given witness `e`.
* `Papers.arxiv_2112_01386.simTranscript`, `simAdaptiveTranscript`:
  the witness-free simulator transcript distribution (`PMF`).
* `Papers.arxiv_2112_01386.honestSequentialTranscript`, `simSequentialTranscript`:
  `R`-round sequential execution and simulation (including adaptive verifiers).

## Main results

* `Papers.arxiv_2112_01386.honestTranscript_complete`:
  every transcript in the support of `honestTranscript` is accepted (perfect completeness).
* `Papers.arxiv_2112_01386.sternRelGame_honest_winProb`:
  the honest prover strategy wins `sternRelGame` with probability `1` on Yes instances.
* `Papers.arxiv_2112_01386.perfect_zero_knowledge_adaptive`:
  exact `PMF` equality between `honestAdaptiveTranscript` and `simAdaptiveTranscript` for any
  adaptive verifier challenge function `f : (Fin 3 → F) → Challenge`.
* `Papers.arxiv_2112_01386.perfect_zero_knowledge_one_round`:
  exact `PMF` equality for the 1-round relativistic protocol (`Theorem 1`, `main.tex:603`).
* `Papers.arxiv_2112_01386.perfect_zero_knowledge_sequential`:
  exact `PMF` equality for the `R`-round sequential protocol (`Theorem 2`, `main.tex:691`, `769`).
-/

public section

namespace Papers.arxiv_2112_01386

open Finset Cslib.Probability.PMF

/-! ### Uniformity on the Hamming Weight Sphere -/

section WeightSphere

/-- The set of binary vectors in `Fin n → ZMod 2` of exact Hamming weight `w`. -/
abbrev WeightSphere (n w : ℕ) : Type :=
  { v : Fin n → ZMod 2 // hammingNorm v = w }

/-- Existence of a binary vector of Hamming weight `w` whenever `w ≤ n`. -/
theorem nonempty_weightSphere {n w : ℕ} (hw : w ≤ n) : Nonempty (WeightSphere n w) := by
  refine ⟨⟨fun i : Fin n ↦ if i.val < w then 1 else 0, ?_⟩⟩
  rw [hammingNorm]
  have hfilter :
      (Finset.univ.filter fun i : Fin n ↦ (if i.val < w then (1 : ZMod 2) else 0) ≠ 0) =
        Finset.univ.filter fun i : Fin n ↦ i.val < w := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h
    · exact ⟨fun _ ↦ h, fun _ ↦ by decide⟩
    · exact ⟨fun h0 ↦ absurd rfl h0, fun h' ↦ absurd h' h⟩
  rw [hfilter]
  have hbij : (Finset.univ.filter fun i : Fin n ↦ i.val < w).card =
      (Finset.univ : Finset (Fin w)).card := by
    refine Finset.card_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ hab
      exact Fin.ext (Fin.mk.inj hab)
    · intro j _
      exact ⟨⟨j.val, lt_of_lt_of_le j.isLt hw⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
  rw [hbij, Finset.card_univ, Fintype.card_fin]

private theorem exists_perm_permuteVec {n : ℕ} {u v : Fin n → ZMod 2}
    (huv : hammingNorm u = hammingNorm v) :
    ∃ τ : Equiv.Perm (Fin n), permuteVec τ u = v := by
  classical
  let Su := Finset.univ.filter fun i : Fin n ↦ u i ≠ 0
  let Sv := Finset.univ.filter fun i : Fin n ↦ v i ≠ 0
  have hcardS : Fintype.card { i : Fin n // i ∈ Su } = Fintype.card { i : Fin n // i ∈ Sv } := by
    simp only [Fintype.card_coe]
    exact huv
  have hcardC : Fintype.card { i : Fin n // i ∉ Su } = Fintype.card { i : Fin n // i ∉ Sv } := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hcardS]
  let e1 : { i : Fin n // i ∈ Su } ≃ { i : Fin n // i ∈ Sv } := Fintype.equivOfCardEq hcardS
  let e2 : { i : Fin n // i ∉ Su } ≃ { i : Fin n // i ∉ Sv } := Fintype.equivOfCardEq hcardC
  let τ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ Su)).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ Sv)))
  refine ⟨τ, ?_⟩
  ext j
  rw [permuteVec_apply]
  have hmem : τ.symm j ∈ Su ↔ j ∈ Sv := by
    change ((Equiv.sumCompl (· ∈ Su))
      ((Equiv.sumCongr e1.symm e2.symm) ((Equiv.sumCompl (· ∈ Sv)).symm j))) ∈ Su ↔ j ∈ Sv
    by_cases hj : j ∈ Sv
    · simp only [hj, iff_true, Equiv.sumCompl_symm_apply_of_pos hj, Equiv.sumCongr_apply,
        Sum.map_inl, Equiv.sumCompl_apply_inl]
      exact (e1.symm ⟨j, hj⟩).2
    · simp only [hj, iff_false, Equiv.sumCompl_symm_apply_of_neg hj, Equiv.sumCongr_apply,
        Sum.map_inr, Equiv.sumCompl_apply_inr]
      exact (e2.symm ⟨j, hj⟩).2
  have hz : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by
    intro x hx
    fin_cases x
    · exact absurd rfl hx
    · rfl
  by_cases hj : j ∈ Sv
  · have hu1 : u (τ.symm j) ≠ 0 := (Finset.mem_filter.mp (hmem.mpr hj)).2
    have hv1 : v j ≠ 0 := (Finset.mem_filter.mp hj).2
    rw [hz _ hu1, hz _ hv1]
  · have hu0 : u (τ.symm j) = 0 := by
      by_contra hne
      exact hj (hmem.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
    have hv0 : v j = 0 := by
      by_contra hne
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    rw [hu0, hv0]

/-- Applying a uniformly random permutation `σ ∈ S_n` to any fixed binary vector `e` of Hamming
weight `w` produces the uniform distribution over `WeightSphere n w`. -/
theorem uniform_perm_permuteVec {n w : ℕ} {e : Fin n → ZMod 2} (he : hammingNorm e = w)
    [Nonempty (WeightSphere n w)] :
    (uniformOfFintype (Equiv.Perm (Fin n))).map
        (fun σ ↦ (⟨permuteVec σ e, by rw [hammingNorm_permuteVec, he]⟩ : WeightSphere n w)) =
      uniformOfFintype (WeightSphere n w) := by
  classical
  let f : Equiv.Perm (Fin n) → WeightSphere n w :=
    fun σ ↦ ⟨permuteVec σ e, by rw [hammingNorm_permuteVec, he]⟩
  have hfiber_eq : ∀ v : WeightSphere n w,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ f σ = v).card =
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ permuteVec σ e = e).card := by
    intro v
    obtain ⟨τ, hτ⟩ := exists_perm_permuteVec (he.trans v.2.symm)
    refine Finset.card_bij (fun σ _ ↦ τ⁻¹ * σ) ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      have h1 : permuteVec σ e = v.1 := congrArg Subtype.val hσ
      rw [permuteVec_mul, h1, ← hτ, permuteVec_inv_self]
    · intro σ₁ _ σ₂ _ h
      exact mul_left_cancel h
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      refine ⟨τ * σ, ?_, by simp⟩
      apply Subtype.ext
      change permuteVec (τ * σ) e = v.1
      rw [permuteVec_mul, hσ, hτ]
  set c := (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ permuteVec σ e = e).card
  have hsum_card : Fintype.card (Equiv.Perm (Fin n)) = Fintype.card (WeightSphere n w) * c := by
    have hpart := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
      (t := (Finset.univ : Finset (WeightSphere n w)))
      (f := f) (fun _ _ ↦ Finset.mem_univ _)
    simp only [Finset.card_univ] at hpart
    rw [hpart]
    calc ∑ v : WeightSphere n w, (Finset.univ.filter fun σ ↦ f σ = v).card
        = ∑ _v : WeightSphere n w, c := Finset.sum_congr rfl fun v _ ↦ hfiber_eq v
      _ = Fintype.card (WeightSphere n w) * c := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hc_pos : 0 < c := by
    have hpos : 0 < Fintype.card (Equiv.Perm (Fin n)) := Fintype.card_pos
    rw [hsum_card] at hpos
    exact Nat.pos_of_mul_pos_left hpos
  ext v
  rw [PMF.map_apply, tsum_fintype, uniformOfFintype_apply]
  have hsum :
      (∑ σ : Equiv.Perm (Fin n),
          if v = f σ then (uniformOfFintype (Equiv.Perm (Fin n))) σ else 0) =
        (c : ENNReal) * (Fintype.card (Equiv.Perm (Fin n)) : ENNReal)⁻¹ := by
    simp_rw [uniformOfFintype_apply]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hswap : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ v = f σ) =
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ f σ = v) := by
      ext σ; simp [eq_comm]
    rw [hswap, hfiber_eq v]
  have hcongr :
      (∑ b : Equiv.Perm (Fin n),
          if v = f b then (uniformOfFintype (Equiv.Perm (Fin n))) b else 0) =
        (c : ENNReal) * (Fintype.card (Equiv.Perm (Fin n)) : ENNReal)⁻¹ := hsum
  have hlhs :
      (∑ b : Equiv.Perm (Fin n),
          @ite ENNReal (v = ⟨permuteVec b e, by rw [hammingNorm_permuteVec, he]⟩)
            (Classical.propDecidable _) ((uniformOfFintype (Equiv.Perm (Fin n))) b) 0) =
        (∑ b : Equiv.Perm (Fin n),
          if v = f b then (uniformOfFintype (Equiv.Perm (Fin n))) b else 0) :=
    Finset.sum_congr rfl fun b _ ↦ by
      by_cases hb : v = f b
      · rw [ite_eq_left hb, ite_eq_left hb]
      · rw [ite_eq_right hb, ite_eq_right hb]
  rw [hlhs, hcongr, hsum_card, Nat.cast_mul, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (ne_of_gt
      Fintype.card_pos))) (Or.inl (ENNReal.natCast_ne_top _))]
  rw [mul_comm ((Fintype.card (WeightSphere n w) : ENNReal)⁻¹), ← mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (ne_of_gt hc_pos)) (ENNReal.natCast_ne_top _),
    one_mul]

end WeightSphere

/-! ### Honest Transcript and Witness-Free Simulator (`Figure 1`, `Theorem 1`) -/

section ProtocolTranscripts

variable {n k : ℕ} {F : Type*} [Field F] [Fintype F]

/-- Reconstruct Bob's Phase 2 opening directly from the Phase 1 commitment vector `Y`,
verifier challenge `B`, randomness `(σ, t)`, and witness `e`. -/
def bobFromY (enc₁ : SternFirstVal n k ↪ F) (encVec : (Fin n → ZMod 2) ↪ F)
    (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)) (e : Fin n → ZMod 2)
    (B Y : Fin 3 → F) (σ : Equiv.Perm (Fin n)) (t : Fin n → ZMod 2) :
    Challenge → BobAnswer F
  | .c1 =>
      let z₂ := encVec (honestZ2 σ t)
      let z₃ := encVec (honestZ3 σ t e)
      ⟨Y 1 - z₂ * B 1, z₂, Y 2 - z₃ * B 2, z₃⟩
  | .c2 =>
      let z₁ := enc₁ (honestZ1 H σ t)
      let z₃ := encVec (honestZ3 σ t e)
      ⟨Y 0 - z₁ * B 0, z₁, Y 2 - z₃ * B 2, z₃⟩
  | .c3 =>
      let z₁ := enc₁ (honestZ1 H σ t)
      let z₂ := encVec (honestZ2 σ t)
      ⟨Y 0 - z₁ * B 0, z₁, Y 1 - z₂ * B 1, z₂⟩

/-- Honest prover transcript distribution for an adaptive verifier choosing `c = f Y` after
observing Phase 1 commitments `Y` (`Figure 1`, `main.tex:578-598`). -/
noncomputable def honestAdaptiveTranscript
    (enc₁ : SternFirstVal n k ↪ F) (encVec : (Fin n → ZMod 2) ↪ F)
    (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)) (e : Fin n → ZMod 2)
    (B : Fin 3 → F) (f : (Fin 3 → F) → Challenge) :
    PMF ((Fin 3 → F) × BobAnswer F) :=
  (uniformOfFintype (Equiv.Perm (Fin n) × (Fin n → ZMod 2) × (Fin 3 → F))).map
    fun r ↦
      let Y := honestAlice enc₁ encVec H e r.1 r.2.1 r.2.2 B
      (Y, honestBob enc₁ encVec H e r.1 r.2.1 r.2.2 (f Y))

/-- Honest prover transcript distribution for fixed verifier inputs `(B, c)` (`Figure 1`). -/
noncomputable def honestTranscript
    (enc₁ : SternFirstVal n k ↪ F) (encVec : (Fin n → ZMod 2) ↪ F)
    (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)) (e : Fin n → ZMod 2)
    (B : Fin 3 → F) (c : Challenge) :
    PMF ((Fin 3 → F) × BobAnswer F) :=
  honestAdaptiveTranscript enc₁ encVec H e B (fun _ ↦ c)

/-- Witness-free simulator for Bob's Phase 2 response given `(Y, B, c)` and the public instance
`(H, s, w)` (with `w ≤ n`, without access to any solution `e`) (`main.tex:761-769`). -/
noncomputable def simBobResponse
    (enc₁ : SternFirstVal n k ↪ F) (encVec : (Fin n → ZMod 2) ↪ F)
    (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)) (s : Fin (n - k) → ZMod 2) (w : ℕ)
    (hw : w ≤ n) (B Y : Fin 3 → F) : Challenge → PMF (BobAnswer F)
  | .c1 =>
      let _ : Nonempty (WeightSphere n w) := nonempty_weightSphere hw
      (uniformOfFintype ((Fin n → ZMod 2) × WeightSphere n w)).map fun uv ↦
        let z₂ := encVec uv.1
        let z₃ := encVec (uv.1 + uv.2.1)
        ⟨Y 1 - z₂ * B 1, z₂, Y 2 - z₃ * B 2, z₃⟩
  | .c2 =>
      (uniformOfFintype (Equiv.Perm (Fin n) × (Fin n → ZMod 2))).map fun σu ↦
        let z₁ := enc₁ ⟨σu.1, Cslib.Code.syndrome H σu.2 + s⟩
        let z₃ := encVec (permuteVec σu.1 σu.2)
        ⟨Y 0 - z₁ * B 0, z₁, Y 2 - z₃ * B 2, z₃⟩
  | .c3 =>
      (uniformOfFintype (Equiv.Perm (Fin n) × (Fin n → ZMod 2))).map fun σt ↦
        let z₁ := enc₁ ⟨σt.1, Cslib.Code.syndrome H σt.2⟩
        let z₂ := encVec (permuteVec σt.1 σt.2)
        ⟨Y 0 - z₁ * B 0, z₁, Y 1 - z₂ * B 1, z₂⟩

/-- Witness-free simulator transcript distribution for an adaptive verifier `f : (Fin 3 → F) →
Challenge`: sample uniform `Y ∈ 𝔽_Q^3`, query `c = f Y`, and simulate Bob's response. -/
noncomputable def simAdaptiveTranscript
    (enc₁ : SternFirstVal n k ↪ F) (encVec : (Fin n → ZMod 2) ↪ F)
    (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)) (s : Fin (n - k) → ZMod 2) (w : ℕ)
    (hw : w ≤ n) (B : Fin 3 → F) (f : (Fin 3 → F) → Challenge) :
    PMF ((Fin 3 → F) × BobAnswer F) :=
  (uniformOfFintype (Fin 3 → F)).bind fun Y ↦
    (simBobResponse enc₁ encVec H s w hw B Y (f Y)).map fun az ↦ (Y, az)

/-- Witness-free simulator transcript distribution for fixed verifier inputs `(B, c)`. -/
noncomputable def simTranscript
    (enc₁ : SternFirstVal n k ↪ F) (encVec : (Fin n → ZMod 2) ↪ F)
    (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)) (s : Fin (n - k) → ZMod 2) (w : ℕ)
    (hw : w ≤ n) (B : Fin 3 → F) (c : Challenge) :
    PMF ((Fin 3 → F) × BobAnswer F) :=
  simAdaptiveTranscript enc₁ encVec H s w hw B (fun _ ↦ c)

/-- **Perfect completeness (transcript support)** (`Figure 1`, `Theorem 1`, `main.tex:603`, `767`):
every transcript produced by `honestTranscript` on a Yes instance is accepted by the verifier. -/
theorem honestTranscript_complete
    {H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)} {s : Fin (n - k) → ZMod 2} {w : ℕ}
    {e : Fin n → ZMod 2} (he : IsSDSolution H s w e)
    (enc₁ : SternFirstVal n k ↪ F) (encVec : (Fin n → ZMod 2) ↪ F)
    (B : Fin 3 → F) (c : Challenge) (tr : (Fin 3 → F) × BobAnswer F)
    (htr : tr ∈ (honestTranscript enc₁ encVec H e B c).support) :
    sternRelAccepts H s w enc₁ encVec B c tr.1 tr.2 := by
  rw [honestTranscript, honestAdaptiveTranscript, PMF.mem_support_map_iff] at htr
  obtain ⟨⟨σ, t, a⟩, _, rfl⟩ := htr
  exact honest_sternRelAccepts he enc₁ encVec σ t a B c

/-- **Perfect completeness (game winning probability)** (`Theorem 1`, `main.tex:603`):
on any Yes instance with witness `e`, the honest prover strategy (for any fixed pre-processing
randomness `(σ, t, a)`) wins `sternRelGame` with probability `1`. -/
theorem sternRelGame_honest_winProb
    {H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)} {s : Fin (n - k) → ZMod 2} {w : ℕ}
    {e : Fin n → ZMod 2} (he : IsSDSolution H s w e)
    (enc₁ : SternFirstVal n k ↪ F) (encVec : (Fin n → ZMod 2) ↪ F)
    (σ : Equiv.Perm (Fin n)) (t : Fin n → ZMod 2) (a : Fin 3 → F) :
    (sternRelGame H s w enc₁ encVec).winProb
        (honestAlice enc₁ encVec H e σ t a) (honestBob enc₁ encVec H e σ t a) = 1 := by
  rw [Cslib.PCP.TwoProverGame.winProb]
  have hset : { q : (Fin 3 → F) × Challenge |
      (sternRelGame H s w enc₁ encVec).accepts q.1 q.2
        (honestAlice enc₁ encVec H e σ t a q.1) (honestBob enc₁ encVec H e σ t a q.2) } =
      Set.univ := by
    ext ⟨B, c⟩
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, sternRelGame_accepts]
    exact honest_sternRelAccepts he enc₁ encVec σ t a B c
  rw [hset, (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _), ENNReal.toReal_one]

/-- Internal bijection expressing Phase 1 commitments as an independent uniform draw `Y`. -/
private def aliceMaskEquiv
    (enc₁ : SternFirstVal n k ↪ F) (encVec : (Fin n → ZMod 2) ↪ F)
    (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)) (e : Fin n → ZMod 2)
    (B : Fin 3 → F) :
    (Equiv.Perm (Fin n) × (Fin n → ZMod 2) × (Fin 3 → F)) ≃
      (Fin 3 → F) × (Equiv.Perm (Fin n) × (Fin n → ZMod 2)) where
  toFun r := (honestAlice enc₁ encVec H e r.1 r.2.1 r.2.2 B, (r.1, r.2.1))
  invFun p :=
    (p.2.1, p.2.2, fun i ↦ match i with
      | ⟨0, _⟩ => p.1 0 - enc₁ (honestZ1 H p.2.1 p.2.2) * B 0
      | ⟨1, _⟩ => p.1 1 - encVec (honestZ2 p.2.1 p.2.2) * B 1
      | ⟨2, _⟩ => p.1 2 - encVec (honestZ3 p.2.1 p.2.2 e) * B 2)
  left_inv r := by
    rcases r with ⟨σ, t, a⟩
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext i
    fin_cases i
    · change honestAlice enc₁ encVec H e σ t a B 0 - enc₁ (honestZ1 H σ t) * B 0 = a 0
      rw [honestAlice_zero, fqCommit_sub_mul]
    · change honestAlice enc₁ encVec H e σ t a B 1 - encVec (honestZ2 σ t) * B 1 = a 1
      rw [honestAlice_one, fqCommit_sub_mul]
    · change honestAlice enc₁ encVec H e σ t a B 2 - encVec (honestZ3 σ t e) * B 2 = a 2
      rw [honestAlice_two, fqCommit_sub_mul]
  right_inv p := by
    rcases p with ⟨Y, σ, t⟩
    refine Prod.ext ?_ rfl
    funext i
    fin_cases i
    · change honestAlice enc₁ encVec H e σ t _ B 0 = Y 0
      rw [honestAlice_zero, fqCommit_sub_mul_left]
    · change honestAlice enc₁ encVec H e σ t _ B 1 = Y 1
      rw [honestAlice_one, fqCommit_sub_mul_left]
    · change honestAlice enc₁ encVec H e σ t _ B 2 = Y 2
      rw [honestAlice_two, fqCommit_sub_mul_left]

omit [Fintype F] in
private theorem honestBob_eq_bobFromY
    (enc₁ : SternFirstVal n k ↪ F) (encVec : (Fin n → ZMod 2) ↪ F)
    (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)) (e : Fin n → ZMod 2)
    (B : Fin 3 → F) (σ : Equiv.Perm (Fin n)) (t : Fin n → ZMod 2) (a : Fin 3 → F)
    (c : Challenge) :
    honestBob enc₁ encVec H e σ t a c =
      bobFromY enc₁ encVec H e B (honestAlice enc₁ encVec H e σ t a B) σ t c := by
  cases c with
  | c1 =>
      simp only [honestBob_c1, bobFromY, honestAlice_one, honestAlice_two, fqCommit_sub_mul]
  | c2 =>
      simp only [honestBob_c2, bobFromY, honestAlice_zero, honestAlice_two, fqCommit_sub_mul]
  | c3 =>
      simp only [honestBob_c3, bobFromY, honestAlice_zero, honestAlice_one, fqCommit_sub_mul]

omit [Fintype F] in
private theorem bobFromY_dist_eq_simBobResponse
    {H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)} {s : Fin (n - k) → ZMod 2} {w : ℕ}
    {e : Fin n → ZMod 2} (he : IsSDSolution H s w e)
    (enc₁ : SternFirstVal n k ↪ F) (encVec : (Fin n → ZMod 2) ↪ F)
    (B Y : Fin 3 → F) (c : Challenge) :
    (uniformOfFintype (Equiv.Perm (Fin n) × (Fin n → ZMod 2))).map
        (fun σt ↦ bobFromY enc₁ encVec H e B Y σt.1 σt.2 c) =
      simBobResponse enc₁ encVec H s w he.weight_le B Y c := by
  cases c with
  | c3 =>
      rw [simBobResponse]
      congr 1
      funext ⟨σ, t⟩
      have hz1 : honestZ1 H σ t = ⟨σ, Cslib.Code.syndrome H t⟩ := by
        ext <;> simp
      simp only [bobFromY, hz1, honestZ2_eq]
  | c2 =>
      let eqv : (Equiv.Perm (Fin n) × (Fin n → ZMod 2)) ≃
          (Equiv.Perm (Fin n) × (Fin n → ZMod 2)) :=
        { toFun := fun σt ↦ (σt.1, σt.2 + e)
          invFun := fun σu ↦ (σu.1, σu.2 + e)
          left_inv := fun ⟨σ, t⟩ ↦ Prod.ext rfl (by
            dsimp only; rw [add_assoc, zmod2_vec_add_self, add_zero])
          right_inv := fun ⟨σ, u⟩ ↦ Prod.ext rfl (by
            dsimp only; rw [add_assoc, zmod2_vec_add_self, add_zero]) }
      have hcomp :
          (fun σt : Equiv.Perm (Fin n) × (Fin n → ZMod 2) ↦
              bobFromY enc₁ encVec H e B Y σt.1 σt.2 .c2) =
            (fun σu : Equiv.Perm (Fin n) × (Fin n → ZMod 2) ↦
              let z₁ := enc₁ ⟨σu.1, Cslib.Code.syndrome H σu.2 + s⟩
              let z₃ := encVec (permuteVec σu.1 σu.2)
              BobAnswer.mk (Y 0 - z₁ * B 0) z₁ (Y 2 - z₃ * B 2) z₃) ∘ eqv := by
        funext ⟨σ, t⟩
        have hsyn : Cslib.Code.syndrome H (t + e) + s = Cslib.Code.syndrome H t := by
          rw [Cslib.Code.syndrome_eq, Matrix.mulVec_add, ← Cslib.Code.syndrome_eq,
            ← Cslib.Code.syndrome_eq, he.syndrome_eq, add_assoc, zmod2_vec_add_self, add_zero]
        have hz1 : honestZ1 H σ t = ⟨σ, Cslib.Code.syndrome H (t + e) + s⟩ :=
          SternFirstVal.ext (honestZ1_perm H σ t) (by rw [honestZ1_syndrome, hsyn])
        simp only [Function.comp_apply, eqv, Equiv.coe_fn_mk, bobFromY, hz1, honestZ3_eq]
      rw [hcomp, ← PMF.map_comp, uniformOfFintype_map_equiv eqv]
      rfl
  | c1 =>
      let _ : Nonempty (WeightSphere n w) := nonempty_weightSphere he.weight_le
      let eqv : (Equiv.Perm (Fin n) × (Fin n → ZMod 2)) ≃
          ((Fin n → ZMod 2) × Equiv.Perm (Fin n)) :=
        { toFun := fun σt ↦ (permuteVec σt.1 σt.2, σt.1)
          invFun := fun uσ ↦ (uσ.2, permuteVec uσ.2⁻¹ uσ.1)
          left_inv := fun ⟨σ, t⟩ ↦ Prod.ext rfl (permuteVec_inv_self σ t)
          right_inv := fun ⟨u, σ⟩ ↦ Prod.ext (permuteVec_self_inv σ u) rfl }
      let g : (Fin n → ZMod 2) × WeightSphere n w → BobAnswer F := fun uv ↦
        let z₂ := encVec uv.1
        let z₃ := encVec (uv.1 + uv.2.1)
        ⟨Y 1 - z₂ * B 1, z₂, Y 2 - z₃ * B 2, z₃⟩
      let hsph : (Fin n → ZMod 2) × Equiv.Perm (Fin n) →
          (Fin n → ZMod 2) × WeightSphere n w :=
        fun uσ ↦ (uσ.1, ⟨permuteVec uσ.2 e, by rw [hammingNorm_permuteVec, he.hammingNorm_eq]⟩)
      have hcomp :
          (fun σt : Equiv.Perm (Fin n) × (Fin n → ZMod 2) ↦
              bobFromY enc₁ encVec H e B Y σt.1 σt.2 .c1) =
            (g ∘ hsph) ∘ eqv := by
        funext ⟨σ, t⟩
        simp only [Function.comp_apply, eqv, Equiv.coe_fn_mk, hsph, g, bobFromY, honestZ2_eq,
          honestZ3_eq, permuteVec_add]
      rw [hcomp, ← PMF.map_comp, uniformOfFintype_map_equiv eqv, ← PMF.map_comp]
      have hdist :
          (uniformOfFintype ((Fin n → ZMod 2) × Equiv.Perm (Fin n))).map hsph =
            uniformOfFintype ((Fin n → ZMod 2) × WeightSphere n w) := by
        rw [← uniformOfFintype_prod, ← uniformOfFintype_prod, PMF.map_bind]
        congr 1
        funext u
        rw [PMF.map_comp]
        have hpair :
            hsph ∘ (fun σ : Equiv.Perm (Fin n) ↦ (u, σ)) =
              (fun v : WeightSphere n w ↦ (u, v)) ∘
                (fun σ : Equiv.Perm (Fin n) ↦
                  (⟨permuteVec σ e, by rw [hammingNorm_permuteVec, he.hammingNorm_eq]⟩ :
                    WeightSphere n w)) := rfl
        rw [hpair, ← PMF.map_comp, uniform_perm_permuteVec he.hammingNorm_eq]
      rw [hdist]
      rfl

/-- **Perfect zero-knowledge against arbitrary adaptive verifiers** (`Theorem 1`, `Appendix B`,
`Appendix C`, `main.tex:603`, `761-769`): on any Yes instance with witness `e`, the honest
prover's transcript distribution equals the witness-free simulator's distribution identically. -/
theorem perfect_zero_knowledge_adaptive
    {H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)} {s : Fin (n - k) → ZMod 2} {w : ℕ}
    {e : Fin n → ZMod 2} (he : IsSDSolution H s w e)
    (enc₁ : SternFirstVal n k ↪ F) (encVec : (Fin n → ZMod 2) ↪ F)
    (B : Fin 3 → F) (f : (Fin 3 → F) → Challenge) :
    honestAdaptiveTranscript enc₁ encVec H e B f =
      simAdaptiveTranscript enc₁ encVec H s w he.weight_le B f := by
  let eqv := aliceMaskEquiv enc₁ encVec H e B
  have hcomp :
      (fun r : Equiv.Perm (Fin n) × (Fin n → ZMod 2) × (Fin 3 → F) ↦
          let Y := honestAlice enc₁ encVec H e r.1 r.2.1 r.2.2 B
          (Y, honestBob enc₁ encVec H e r.1 r.2.1 r.2.2 (f Y))) =
        (fun p : (Fin 3 → F) × (Equiv.Perm (Fin n) × (Fin n → ZMod 2)) ↦
          (p.1, bobFromY enc₁ encVec H e B p.1 p.2.1 p.2.2 (f p.1))) ∘ eqv := by
    funext ⟨σ, t, a⟩
    simp only [Function.comp_apply, eqv, aliceMaskEquiv]
    exact Prod.ext rfl (honestBob_eq_bobFromY enc₁ encVec H e B σ t a _)
  rw [honestAdaptiveTranscript, hcomp, ← PMF.map_comp, uniformOfFintype_map_equiv eqv,
    ← uniformOfFintype_prod, PMF.map_bind, simAdaptiveTranscript]
  congr 1
  funext Y
  rw [PMF.map_comp]
  have hinner :
      (fun p : (Fin 3 → F) × (Equiv.Perm (Fin n) × (Fin n → ZMod 2)) ↦
          (p.1, bobFromY enc₁ encVec H e B p.1 p.2.1 p.2.2 (f p.1))) ∘
        (fun σt : Equiv.Perm (Fin n) × (Fin n → ZMod 2) ↦ (Y, σt)) =
      (fun az : BobAnswer F ↦ (Y, az)) ∘
        (fun σt : Equiv.Perm (Fin n) × (Fin n → ZMod 2) ↦
          bobFromY enc₁ encVec H e B Y σt.1 σt.2 (f Y)) := rfl
  rw [hinner, ← PMF.map_comp, bobFromY_dist_eq_simBobResponse he enc₁ encVec B Y (f Y)]

/-- **Perfect zero-knowledge for the 1-round relativistic protocol** (`Theorem 1`,
`main.tex:603`, `769`). -/
theorem perfect_zero_knowledge_one_round
    {H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)} {s : Fin (n - k) → ZMod 2} {w : ℕ}
    {e : Fin n → ZMod 2} (he : IsSDSolution H s w e)
    (enc₁ : SternFirstVal n k ↪ F) (encVec : (Fin n → ZMod 2) ↪ F)
    (B : Fin 3 → F) (c : Challenge) :
    honestTranscript enc₁ encVec H e B c =
      simTranscript enc₁ encVec H s w he.weight_le B c :=
  perfect_zero_knowledge_adaptive he enc₁ encVec B (fun _ ↦ c)

/-- `R`-round sequential honest transcript distribution with independent per-round randomness
(`Figure 2`, `Theorem 2`, `main.tex:635`, `691`, `769`). -/
noncomputable def honestSequentialTranscript (R : ℕ)
    (enc₁ : SternFirstVal n k ↪ F) (encVec : (Fin n → ZMod 2) ↪ F)
    (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)) (e : Fin n → ZMod 2)
    (Bs : Fin R → Fin 3 → F) (cs : Fin R → Challenge) :
    PMF (Fin R → (Fin 3 → F) × BobAnswer F) :=
  Cslib.Probability.PMF.pi fun i ↦ honestTranscript enc₁ encVec H e (Bs i) (cs i)

/-- `R`-round sequential witness-free simulator transcript distribution (`main.tex:691`, `769`). -/
noncomputable def simSequentialTranscript (R : ℕ)
    (enc₁ : SternFirstVal n k ↪ F) (encVec : (Fin n → ZMod 2) ↪ F)
    (H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)) (s : Fin (n - k) → ZMod 2) (w : ℕ)
    (hw : w ≤ n) (Bs : Fin R → Fin 3 → F) (cs : Fin R → Challenge) :
    PMF (Fin R → (Fin 3 → F) × BobAnswer F) :=
  Cslib.Probability.PMF.pi fun i ↦ simTranscript enc₁ encVec H s w hw (Bs i) (cs i)

/-- **Perfect zero-knowledge under `R`-round sequential repetition** (`Theorem 2`, `Appendix C`,
`main.tex:691`, `769`): sequential repetition of the 1-round protocol preserves perfect
zero-knowledge identically. -/
theorem perfect_zero_knowledge_sequential (R : ℕ)
    {H : Matrix (Fin (n - k)) (Fin n) (ZMod 2)} {s : Fin (n - k) → ZMod 2} {w : ℕ}
    {e : Fin n → ZMod 2} (he : IsSDSolution H s w e)
    (enc₁ : SternFirstVal n k ↪ F) (encVec : (Fin n → ZMod 2) ↪ F)
    (Bs : Fin R → Fin 3 → F) (cs : Fin R → Challenge) :
    honestSequentialTranscript R enc₁ encVec H e Bs cs =
      simSequentialTranscript R enc₁ encVec H s w he.weight_le Bs cs := by
  simp only [honestSequentialTranscript, simSequentialTranscript]
  congr 1
  funext i
  exact perfect_zero_knowledge_one_round he enc₁ encVec (Bs i) (cs i)

end ProtocolTranscripts

end Papers.arxiv_2112_01386
