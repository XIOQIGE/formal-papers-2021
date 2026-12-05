module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhaskar Roberts, Mark Zhandry, "Franchised
   Quantum Money", arXiv:2110.09733, https://arxiv.org/abs/2110.09733. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Negligible
public import Papers.arxiv_2110_09733.FullFQMDist
public import Papers.arxiv_2110_09733.FullFQMDistSab
public import Papers.arxiv_2110_09733.FullFQMPair
public import Papers.arxiv_2110_09733.SimpleFQMSecurity
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full FQM Security Against Counterfeiting and Sabotage (`thm:h3_h4`, `thm:counterfeiting`)

This module completes the security proof of the Full FQM construction (`main.tex:626-669`):

* **Lemma `thm:h3_h4`** (`lemma_h3_h4`, `main.tex:658-666`): derandomizing over `advKeys` fibers
  and invoking `lemma_h2_h3` on a `2`-output `SimpleCounterfeitAdv P` bounds
  `fullH3FullCounterfeitWin A lam` by
  `m_notes(λ) · u(λ)^2 · 4 · (2^24 + 768^2 · T(λ)^2) · 2^{-(m(λ) - C(λ) · t(λ))}`.
* **Quantitative reductions** (`fullFQM_counterfeiting_reduction`, `fullFQM_sabotage_reduction`):
  combine all hybrids (`h0 → h1 → h1' → h2 → h3_full → h4`).
* **Theorem `thm:counterfeiting`** (`fullFQM_secure_counterfeiting`, `fullFQM_secure_sabotage`,
  `main.tex:626-669`): negligible counterfeiting and sabotage probabilities under EUF-CMA security
  of `Sig` and CPA security of `Enc`.
-/

public section

namespace Papers.arxiv_2110_09733

open Finset Cslib.Quantum Cslib.Crypto Cslib.Crypto.Game Cslib.Probability.PMF
open scoped BigOperators NNReal ENNReal

/-! ### Lemma `thm:h3_h4`: Reduction from `h3_full` to `h4` (`main.tex:658-666`) -/

private noncomputable def mkSimpleAdvAt (P : SimpleParams) (lam : ℕ) (T : ℕ → ℕ)
    (T_poly : Cslib.PolynomiallyBounded T) (W : Type) [Fintype W] [DecidableEq W] (w₀ : W)
    (U_at : (Fin (P.C lam) → SimpleSVK (2 * P.m lam)) → ℕ →
      SimpleCounterfeitState (P.N lam) (P.C lam) (P.m lam) 2 W →ₗᵢ[ℂ]
        SimpleCounterfeitState (P.N lam) (P.C lam) (P.m lam) 2 W)
    (E_at : (Fin (P.C lam) → SimpleSVK (2 * P.m lam)) →
      EuclideanSpace ℂ (Vec (2 * P.m lam)) →ₗᵢ[ℂ]
        SimpleCounterfeitState (P.N lam) (P.C lam) (P.m lam) 2 W) :
    SimpleCounterfeitAdv P where
  u _ := 2
  T := T
  u_poly := Cslib.PolynomiallyBounded.const 2
  T_poly := T_poly
  W₀ _ := W
  U l keys k :=
    if hl : l = lam then by subst hl; exact U_at keys k
    else LinearIsometry.id
  E l keys :=
    if hl : l = lam then by subst hl; exact E_at keys
    else dummySimpleEmbedIso (P.C_lt_N l) w₀
  ids l _ _ := ⟨0, by have := P.C_lt_N l; omega⟩

private theorem mkSimpleAdvAt_U_self (P : SimpleParams) (lam : ℕ) (T : ℕ → ℕ)
    (T_poly : Cslib.PolynomiallyBounded T) (W : Type) [Fintype W] [DecidableEq W] (w₀ : W)
    (U_at : (Fin (P.C lam) → SimpleSVK (2 * P.m lam)) → ℕ →
      SimpleCounterfeitState (P.N lam) (P.C lam) (P.m lam) 2 W →ₗᵢ[ℂ]
        SimpleCounterfeitState (P.N lam) (P.C lam) (P.m lam) 2 W)
    (E_at : (Fin (P.C lam) → SimpleSVK (2 * P.m lam)) →
      EuclideanSpace ℂ (Vec (2 * P.m lam)) →ₗᵢ[ℂ]
        SimpleCounterfeitState (P.N lam) (P.C lam) (P.m lam) 2 W)
    (keys : Fin (P.C lam) → SimpleSVK (2 * P.m lam)) :
    (mkSimpleAdvAt P lam T T_poly W w₀ U_at E_at).U lam keys = U_at keys := by
  funext k; dsimp only [mkSimpleAdvAt]; split_ifs with h
  · rfl
  · exact absurd rfl h

private theorem mkSimpleAdvAt_E_self (P : SimpleParams) (lam : ℕ) (T : ℕ → ℕ)
    (T_poly : Cslib.PolynomiallyBounded T) (W : Type) [Fintype W] [DecidableEq W] (w₀ : W)
    (U_at : (Fin (P.C lam) → SimpleSVK (2 * P.m lam)) → ℕ →
      SimpleCounterfeitState (P.N lam) (P.C lam) (P.m lam) 2 W →ₗᵢ[ℂ]
        SimpleCounterfeitState (P.N lam) (P.C lam) (P.m lam) 2 W)
    (E_at : (Fin (P.C lam) → SimpleSVK (2 * P.m lam)) →
      EuclideanSpace ℂ (Vec (2 * P.m lam)) →ₗᵢ[ℂ]
        SimpleCounterfeitState (P.N lam) (P.C lam) (P.m lam) 2 W)
    (keys : Fin (P.C lam) → SimpleSVK (2 * P.m lam)) :
    (mkSimpleAdvAt P lam T T_poly W w₀ U_at E_at).E lam keys = E_at keys := by
  dsimp only [mkSimpleAdvAt]; split_ifs with h
  · rfl
  · exact absurd rfl h

/-- **Lemma `thm:h3_h4`** (`main.tex:658-666`): for any Full FQM counterfeiting adversary `A` and
any `lam` with `8 ≤ P.m lam - P.C lam * P.t lam`, the hybrid-`h3_full` counterfeiting win
probability is at most `m_notes(λ) · u(λ)^2 · 4 · (2^24 + 768^2 · T(λ)^2) · 2^{-(m - C t)}`. -/
theorem lemma_h3_h4 {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullCounterfeitAdv P Enc Sig) (lam : ℕ)
    (hm' : 8 ≤ P.m lam - P.C lam * P.t lam) :
    fullH3FullCounterfeitWin A lam ≤
      (A.m_notes lam : ℝ) * (A.u lam : ℝ) ^ 2 *
        (4 * (((2 : ℝ) ^ 24 + 768 ^ 2 * (A.T lam : ℝ) ^ 2) *
          (2 : ℝ)⁻¹ ^ (P.m lam - P.C lam * P.t lam))) := by
  classical
  set N := P.N lam
  set C := P.C lam
  set m := P.m lam
  set t := P.t lam
  have hNC : 0 < N - C := by have := P.C_lt_N lam; omega
  have : Nonempty (Fin m) := ⟨⟨0, P.m_pos lam⟩⟩
  have : Finite (SimpleMSK N (2 * m) t) := finite_simpleMSK N (2 * m) t
  let : Fintype (SimpleMSK N (2 * m) t) := Fintype.ofFinite _
  let : Fintype (FullExpSample P Enc Sig A.m_notes lam) := Fintype.ofFinite _
  set μ := fullExpSamplePMF P Enc Sig A.m_notes lam (2 * m * A.m_notes lam)
  set p := simpleSetupPMF N (2 * m) t (by have := P.m_pos lam; omega)
  set B_pair : ℝ := 4 * (((2 : ℝ) ^ 24 + 768 ^ 2 * (A.T lam : ℝ) ^ 2) *
    (2 : ℝ)⁻¹ ^ (m - C * t))
  have hB_nn : 0 ≤ B_pair := by positivity
  -- Step 1: Bound `fullH3FullCounterfeitWin A lam` by summing `pairAcceptProb` over `(r₀, i < j)`.
  let viewS : FullExpSample P Enc Sig A.m_notes lam → FullAdvView P Enc Sig A.m_notes lam :=
    fun x => (mkCorruptedSVKs x.pk x.sk x.encKeys x.I_all x.J_all, fun r => (x.c r, x.σ r))
  let vpS : FullExpSample P Enc Sig A.m_notes lam →
      (Fin (2 * m) → Enc.CT lam) → Sig.Sig lam → Bool :=
    fun x c' σ' => Sig.verify lam x.pk c' σ' && (findNoteIdx x.c c').isSome
  let VfullS : FullExpSample P Enc Sig A.m_notes lam →
      (Fin (2 * m) → Enc.CT lam) → SubspaceZ2 (2 * m) := fun x c' =>
    match findNoteIdx x.c c' with | some r => (x.bv r).A | none => ⊥
  let WfullS : FullExpSample P Enc Sig A.m_notes lam →
      (Fin (2 * m) → Enc.CT lam) → SubspaceZ2 (2 * m) := fun x c' =>
    match findNoteIdx x.c c' with | some r => orthComplement (x.bv r).A | none => ⊥
  let ΦS : FullExpSample P Enc Sig A.m_notes lam →
      FullCounterfeitState P Enc Sig (A.u lam) (A.W₀ lam) lam := fun x =>
    runValue phaseStep (A.U lam (viewS x))
      (A.E lam (viewS x) (multiSubspaceState (fun r => (x.bv r).A)))
      (genFullVerOracle (vpS x) (fun _ => VfullS x) (fun _ => WfullS x)) (A.T lam)
  have hstep1 : fullH3FullCounterfeitWin A lam ≤
      ∑ r₀ : Fin (A.m_notes lam), ∑ i : Fin (A.u lam), ∑ j : Fin (A.u lam),
        if i < j then
          ∑ x : FullExpSample P Enc Sig A.m_notes lam,
            (μ x).toReal * pairAcceptProb (x.bv r₀).A i j (reassocFullCounterfeit (ΦS x))
        else 0 := by
    rw [fullH3FullCounterfeitWin_eq, fullH2StepCounterfeitWin_eq, fullExpGame_eq_bind_sample,
      succProb_bind_bernoulli]
    have hpt : ∀ x : FullExpSample P Enc Sig A.m_notes lam,
        fullCounterfeitInstWin A lam (viewS x) x.bv (vpS x)
          (stepSubspaceV (P := P) (Enc := Enc) (A.m_notes lam) x.I_all x.J_all x.bv x.c)
          (stepSubspaceW (P := P) (Enc := Enc) (A.m_notes lam) x.I_all x.J_all x.bv x.c) ≤
        ∑ r₀ : Fin (A.m_notes lam), ∑ i : Fin (A.u lam), ∑ j : Fin (A.u lam),
          if i < j then pairAcceptProb (x.bv r₀).A i j (reassocFullCounterfeit (ΦS x)) else 0 := by
      intro x
      have hfind_all : ∀ (c' : Fin (2 * m) → Enc.CT lam)
          (d₁ d₂ : DecidableEq (Fin (2 * m) → Enc.CT lam)),
          @findNoteIdx (A.m_notes lam) (Fin (2 * m) → Enc.CT lam) d₁ x.c c' =
            @findNoteIdx (A.m_notes lam) (Fin (2 * m) → Enc.CT lam) d₂ x.c c' :=
        fun c' d₁ d₂ => congrArg
          (fun d => @findNoteIdx (A.m_notes lam) (Fin (2 * m) → Enc.CT lam) d x.c c')
          (Subsingleton.elim d₁ d₂)
      have hVeq : stepSubspaceV (P := P) (Enc := Enc) (A.m_notes lam) x.I_all x.J_all x.bv x.c =
          fun _ => VfullS x := by
        funext id c'
        rw [stepSubspaceV_full]
        dsimp only [VfullS]
        let inst₀ : DecidableEq (Fin (2 * m) → Enc.CT lam) := inferInstance
        have hcases : @findNoteIdx (A.m_notes lam) _ inst₀ x.c c' = none ∨
            ∃ r, @findNoteIdx (A.m_notes lam) _ inst₀ x.c c' = some r := by
          cases @findNoteIdx (A.m_notes lam) _ inst₀ x.c c' <;> simp
        rcases hcases with h | ⟨r, h⟩
        · have h' : ∀ d : DecidableEq (Fin (2 * m) → Enc.CT lam),
              @findNoteIdx (A.m_notes lam) _ d x.c c' = none := fun d =>
            (hfind_all c' d inst₀).trans h
          simp [h']
        · have h' : ∀ d : DecidableEq (Fin (2 * m) → Enc.CT lam),
              @findNoteIdx (A.m_notes lam) _ d x.c c' = some r := fun d =>
            (hfind_all c' d inst₀).trans h
          simp [h']
      have hWeq : stepSubspaceW (P := P) (Enc := Enc) (A.m_notes lam) x.I_all x.J_all x.bv x.c =
          fun _ => WfullS x := by
        funext id c'
        rw [stepSubspaceW_full]
        dsimp only [WfullS]
        let inst₀ : DecidableEq (Fin (2 * m) → Enc.CT lam) := inferInstance
        have hcases : @findNoteIdx (A.m_notes lam) _ inst₀ x.c c' = none ∨
            ∃ r, @findNoteIdx (A.m_notes lam) _ inst₀ x.c c' = some r := by
          cases @findNoteIdx (A.m_notes lam) _ inst₀ x.c c' <;> simp
        rcases hcases with h | ⟨r, h⟩
        · have h' : ∀ d : DecidableEq (Fin (2 * m) → Enc.CT lam),
              @findNoteIdx (A.m_notes lam) _ d x.c c' = none := fun d =>
            (hfind_all c' d inst₀).trans h
          simp [h']
        · have h' : ∀ d : DecidableEq (Fin (2 * m) → Enc.CT lam),
              @findNoteIdx (A.m_notes lam) _ d x.c c' = some r := fun d =>
            (hfind_all c' d inst₀).trans h
          simp [h']
      rw [fullCounterfeitInstWin_eq, hVeq, hWeq]
      have hbound := genFullCounterfeitProb_h3_le_sum_pairs (A.m_notes_pos lam) x.bv x.c (vpS x)
        (fun c' σ' h => by
          have hs := (Bool.and_eq_true _ _ |>.mp h).2
          rwa [hfind_all c' _ _])
        (reassocFullCounterfeit (ΦS x))
      refine (le_of_eq ?_).trans hbound
      congr 1
      · funext _ c'
        dsimp only [VfullS]
        let inst₀ : DecidableEq (Fin (2 * m) → Enc.CT lam) := inferInstance
        have hcases : @findNoteIdx (A.m_notes lam) _ inst₀ x.c c' = none ∨
            ∃ r, @findNoteIdx (A.m_notes lam) _ inst₀ x.c c' = some r := by
          cases @findNoteIdx (A.m_notes lam) _ inst₀ x.c c' <;> simp
        rcases hcases with h | ⟨r, h⟩
        · have h' : ∀ d : DecidableEq (Fin (2 * m) → Enc.CT lam),
              @findNoteIdx (A.m_notes lam) _ d x.c c' = none := fun d =>
            (hfind_all c' d inst₀).trans h
          simp [h']
        · have h' : ∀ d : DecidableEq (Fin (2 * m) → Enc.CT lam),
              @findNoteIdx (A.m_notes lam) _ d x.c c' = some r := fun d =>
            (hfind_all c' d inst₀).trans h
          simp [h']
      · funext _ c'
        dsimp only [WfullS]
        let inst₀ : DecidableEq (Fin (2 * m) → Enc.CT lam) := inferInstance
        have hcases : @findNoteIdx (A.m_notes lam) _ inst₀ x.c c' = none ∨
            ∃ r, @findNoteIdx (A.m_notes lam) _ inst₀ x.c c' = some r := by
          cases @findNoteIdx (A.m_notes lam) _ inst₀ x.c c' <;> simp
        rcases hcases with h | ⟨r, h⟩
        · have h' : ∀ d : DecidableEq (Fin (2 * m) → Enc.CT lam),
              @findNoteIdx (A.m_notes lam) _ d x.c c' = none := fun d =>
            (hfind_all c' d inst₀).trans h
          simp [h']
        · have h' : ∀ d : DecidableEq (Fin (2 * m) → Enc.CT lam),
              @findNoteIdx (A.m_notes lam) _ d x.c c' = some r := fun d =>
            (hfind_all c' d inst₀).trans h
          simp [h']
    refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) ENNReal.toReal_nonneg).trans
      (le_of_eq ?_)
    have hpull : ∀ x : FullExpSample P Enc Sig A.m_notes lam,
        (μ x).toReal * (∑ r₀ : Fin (A.m_notes lam), ∑ i : Fin (A.u lam), ∑ j : Fin (A.u lam),
          if i < j then pairAcceptProb (x.bv r₀).A i j (reassocFullCounterfeit (ΦS x)) else 0) =
        ∑ r₀ : Fin (A.m_notes lam), ∑ i : Fin (A.u lam), ∑ j : Fin (A.u lam),
          if i < j then
            (μ x).toReal * pairAcceptProb (x.bv r₀).A i j (reassocFullCounterfeit (ΦS x))
          else 0 := fun x => by
      rw [mul_sum]; refine sum_congr rfl fun r₀ _ => ?_
      rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]; refine sum_congr rfl fun j _ => by split_ifs <;> ring
    refine (Finset.sum_congr rfl fun x _ => hpull x).trans ?_
    rw [Finset.sum_comm]; refine sum_congr rfl fun r₀ _ => ?_
    rw [Finset.sum_comm]; refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]; refine sum_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte]
    · simp only [hij, ↓reduceIte, sum_const_zero]
  -- Step 2: For each `(r₀, i < j)`, bound the expected `pairAcceptProb` by `B_pair` via
  -- `advKeys`-fiber derandomization and `lemma_h2_h3` with `u = 2`.
  have hpair_bound : ∀ (r₀ : Fin (A.m_notes lam)) (i j : Fin (A.u lam)), i < j →
      ∑ x : FullExpSample P Enc Sig A.m_notes lam,
        (μ x).toReal * pairAcceptProb (x.bv r₀).A i j (reassocFullCounterfeit (ΦS x)) ≤ B_pair := by
    intro r₀ i j hij
    -- Show `A.W₀ lam` is nonempty using `‖A.E ... (multiSubspaceState ...)‖ = 1`.
    have hW₀_ne : Nonempty (A.W₀ lam) := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      let svkDummy : FullSVK P Enc Sig lam :=
        { pk := Classical.arbitrary _
          I := ∅
          J := ∅
          vKeys := fun _ => none
          wKeys := fun _ => none }
      let view₀ : FullAdvView P Enc Sig A.m_notes lam :=
        (fun _ => svkDummy, fun _ => (fun _ => Classical.arbitrary _, Classical.arbitrary _))
      have h1 : ‖A.E lam view₀ (multiSubspaceState (fun _ : Fin (A.m_notes lam) =>
          (⊥ : SubspaceZ2 (2 * m))))‖ = 1 := by
        rw [(A.E lam view₀).norm_map, norm_multiSubspaceState]
      have h0 : ‖A.E lam view₀ (multiSubspaceState (fun _ : Fin (A.m_notes lam) =>
          (⊥ : SubspaceZ2 (2 * m))))‖ = 0 := by
        have hz : A.E lam view₀ (multiSubspaceState (fun _ : Fin (A.m_notes lam) =>
            (⊥ : SubspaceZ2 (2 * m)))) = 0 := by
          ext ⟨_, _, _, w⟩; exact hempty.elim w
        rw [hz, norm_zero]
      linarith
    -- Factor `μ` into `rest ← restPMF`, `msk ← p`, `(c, σ) ← csPMF rest (advKeys C _ msk)`.
    let Rest := Sig.PK lam × Sig.SK lam × (Fin (2 * m) → Enc.Key lam) ×
      (Fin (A.m_notes lam) → BanknoteVectors m) ×
      (Fin (A.m_notes lam) → Fin (2 * m) → Vec (2 * m))
    let CSPair := (Fin (A.m_notes lam) → Fin (2 * m) → Enc.CT lam) ×
      (Fin (A.m_notes lam) → Sig.Sig lam)
    let : Fintype Rest := Fintype.ofFinite _
    let : Fintype CSPair := Fintype.ofFinite _
    let restPMF : PMF Rest :=
      (Sig.keygen lam).bind fun ⟨pk, sk⟩ =>
        (Cslib.Probability.PMF.pi fun _ : Fin (2 * m) => Enc.keygen lam).bind fun encKeys =>
          (Cslib.Probability.PMF.pi fun _ : Fin (A.m_notes lam) =>
            banknoteVectorsPMF m).bind fun bvOther =>
              (uniformOfFintype (Fin (A.m_notes lam) → Fin (2 * m) → Vec (2 * m))).map fun junk =>
                (pk, sk, encKeys, bvOther, junk)
    let csPMF : Rest → (Fin C → SimpleSVK (2 * m)) → PMF CSPair := fun rest keys =>
      let ⟨_, sk, encKeys, bvOther, junk⟩ := rest
      (Cslib.Probability.PMF.pi fun r : Fin (A.m_notes lam) =>
        Cslib.Probability.PMF.pi fun idx : Fin (2 * m) =>
          Enc.enc lam (encKeys idx)
            (if isAdvEncIdxOfKeys keys idx = true then
              if r = r₀ then keysVecAt keys idx else (bvOther r).realVec idx
            else junk r idx)).bind fun c =>
        (Cslib.Probability.PMF.pi fun r : Fin (A.m_notes lam) =>
          Sig.sign lam sk (c r)).map fun σ => (c, σ)
    let mkSample : Rest → SimpleMSK N (2 * m) t → CSPair →
        FullExpSample P Enc Sig A.m_notes lam := fun rest msk cs =>
      { pk := rest.1
        sk := rest.2.1
        encKeys := rest.2.2.1
        I_all := msk.toIAll
        J_all := msk.toJAll
        bv := Function.update rest.2.2.2.1 r₀ msk.toBanknoteVectors
        c := cs.1
        σ := cs.2 }
    have hμ_fact : μ =
        restPMF.bind fun rest =>
          p.bind fun msk =>
            (csPMF rest (advKeys C (le_of_lt (P.C_lt_N lam)) msk)).map
              (mkSample rest msk) := by
      rw [show μ = (p.bind fun msk =>
            (fullDistAuxPMF P Enc Sig A.m_notes lam r₀ msk).map (FullDistAux.toSample r₀ msk))
          from fullExpSamplePMF_eq_bind_msk_aux P Enc Sig A.m_notes lam r₀]
      have haux_eq : ∀ msk : SimpleMSK N (2 * m) t,
          (fullDistAuxPMF P Enc Sig A.m_notes lam r₀ msk).map (FullDistAux.toSample r₀ msk) =
          restPMF.bind fun rest =>
            (csPMF rest (advKeys C (le_of_lt (P.C_lt_N lam)) msk)).map (mkSample rest msk) := by
        intro msk
        rw [fullDistAuxPMF_eq]
        dsimp only [restPMF, csPMF]
        simp only [PMF.bind_bind, PMF.map_bind, PMF.map_comp, PMF.bind_map, Function.comp_def]
        congr 1; funext pks; rcases pks with ⟨pk, sk⟩; dsimp only
        congr 1; funext encKeys
        congr 1; funext bvOther
        congr 1; funext junk
        have hpt : ∀ (r : Fin (A.m_notes lam)) (idx : Fin (2 * P.m lam)),
            hybridPlaintext (2 * P.m lam * A.m_notes lam)
              (isAdvEncIdx (le_of_lt (P.C_lt_N lam)) msk.toIAll msk.toJAll)
              (fun r' => (Function.update bvOther r₀ msk.toBanknoteVectors r').realVec)
              junk r idx =
            if isAdvEncIdxOfKeys (advKeys C (le_of_lt (P.C_lt_N lam)) msk) idx = true then
              if r = r₀ then keysVecAt (advKeys C (le_of_lt (P.C_lt_N lam)) msk) idx
              else (bvOther r).realVec idx
            else junk r idx := by
          intro r idx
          rw [hybridPlaintext_eq, isAdvEncIdxOfKeys_advKeys]
          have hlt : idx.1 * A.m_notes lam + r.1 < 2 * P.m lam * A.m_notes lam := by
            have h1 : idx.1 + 1 ≤ 2 * P.m lam := idx.isLt
            have h2 : idx.1 * A.m_notes lam + A.m_notes lam = (idx.1 + 1) * A.m_notes lam := by
              ring
            have h3 : (idx.1 + 1) * A.m_notes lam ≤ 2 * P.m lam * A.m_notes lam :=
              Nat.mul_le_mul_right _ h1
            have h4 := r.isLt
            omega
          by_cases hadv : isAdvEncIdx (le_of_lt (P.C_lt_N lam)) msk.toIAll msk.toJAll idx = true
          · simp only [hadv, ↓reduceIte]
            by_cases hr : r = r₀
            · subst hr
              rw [Function.update_self, keysVecAt_advKeys (le_of_lt (P.C_lt_N lam)) msk idx hadv]
              simp
            · simp [hr]
          · simp [hadv, hlt]
        simp_rw [hpt]
        congr 1; funext a; congr 1; funext x
        exact FullExpSample.ext (FullDistAux.toSample_pk _ _ _) (FullDistAux.toSample_sk _ _ _)
          (FullDistAux.toSample_encKeys _ _ _) (FullDistAux.toSample_I_all _ _ _)
          (FullDistAux.toSample_J_all _ _ _) (FullDistAux.toSample_bv _ _ _)
          (FullDistAux.toSample_c _ _ _) (FullDistAux.toSample_σ _ _ _)
      simp_rw [haux_eq]
      exact PMF.bind_comm _ _ _
    -- Rewrite the expectation over `μ` as an average over `rest`, `msk`, `cs`.
    have hexp_eq : ∑ x : FullExpSample P Enc Sig A.m_notes lam,
          (μ x).toReal * pairAcceptProb (x.bv r₀).A i j (reassocFullCounterfeit (ΦS x)) =
        ∑ rest : Rest, (restPMF rest).toReal *
          ∑ msk : SimpleMSK N (2 * m) t, (p msk).toReal *
            ∑ cs : CSPair, (csPMF rest (advKeys C (le_of_lt (P.C_lt_N lam)) msk) cs).toReal *
              pairAcceptProb msk.A i j (reassocFullCounterfeit (ΦS (mkSample rest msk cs))) := by
      have hbind_sum : ∀ {α β : Type} [Fintype α] [Fintype β] (q : PMF α) (f : α → PMF β)
          (g : β → ℝ),
          ∑ b : β, ((q.bind f) b).toReal * g b =
            ∑ a : α, (q a).toReal * ∑ b : β, (f a b).toReal * g b := by
        intro α β _ _ q f g
        have hstep : ∀ b : β, ((q.bind f) b).toReal * g b =
            ∑ a : α, (q a).toReal * ((f a b).toReal * g b) := by
          intro b
          rw [PMF.bind_apply, tsum_fintype,
            ENNReal.toReal_sum (fun a _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
              (PMF.apply_ne_top _ _)), Finset.sum_mul]
          refine sum_congr rfl fun a _ => ?_
          rw [ENNReal.toReal_mul, mul_assoc]
        simp_rw [hstep]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun a _ => by rw [← mul_sum]
      have hmap_sum : ∀ {α β : Type} [Fintype α] [Fintype β] (q : PMF α) (f : α → β)
          (g : β → ℝ),
          ∑ b : β, ((q.map f) b).toReal * g b = ∑ a : α, (q a).toReal * g (f a) := by
        intro α β _ _ q f g
        change ∑ b : β, ((q.bind (fun a => PMF.pure (f a))) b).toReal * g b = _
        rw [hbind_sum]
        refine sum_congr rfl fun a _ => ?_
        congr 1
        rw [Finset.sum_eq_single (f a)
          (fun b _ hb => by simp [PMF.pure_apply, hb])
          (fun h => absurd (mem_univ _) h)]
        simp
      rw [hμ_fact, hbind_sum]
      refine sum_congr rfl fun rest _ => ?_
      congr 1
      rw [hbind_sum]
      refine sum_congr rfl fun msk _ => ?_
      congr 1
      rw [hmap_sum]
      refine sum_congr rfl fun cs _ => ?_
      have hA : ((mkSample rest msk cs).bv r₀).A = msk.A := by
        simp [mkSample, SimpleMSK.toBanknoteVectors_A]
      rw [hA]
    -- Fix `rest : Rest`, derandomize `cs` as a function of `keys`, and apply `lemma_h2_h3`.
    have hrest_le : ∀ rest : Rest,
        (∑ msk : SimpleMSK N (2 * m) t, (p msk).toReal *
          ∑ cs : CSPair, (csPMF rest (advKeys C (le_of_lt (P.C_lt_N lam)) msk) cs).toReal *
            pairAcceptProb msk.A i j (reassocFullCounterfeit (ΦS (mkSample rest msk cs)))) ≤
          B_pair := by
      intro rest
      rcases rest with ⟨pk, sk, encKeys, bvOther, junk⟩
      let fibVal : (Fin C → SimpleSVK (2 * m)) → CSPair → ℝ := fun keys cs =>
        ∑ msk ∈ Finset.univ.filter (fun msk : SimpleMSK N (2 * m) t =>
            advKeys C (le_of_lt (P.C_lt_N lam)) msk = keys),
          (p msk).toReal *
            pairAcceptProb msk.A i j
              (reassocFullCounterfeit (ΦS (mkSample (pk, sk, encKeys, bvOther, junk) msk cs)))
      have hcs_ne : Nonempty CSPair := ⟨(fun _ _ => Classical.arbitrary _,
        fun _ => Classical.arbitrary _)⟩
      have hmax : ∀ keys : Fin C → SimpleSVK (2 * m),
          ∃ csStar : CSPair, ∀ cs : CSPair, fibVal keys cs ≤ fibVal keys csStar := fun keys => by
        rcases Finset.exists_max_image (Finset.univ : Finset CSPair) (fibVal keys)
          Finset.univ_nonempty with ⟨csStar, _, hle⟩
        exact ⟨csStar, fun cs => hle cs (mem_univ cs)⟩
      let csStar : (Fin C → SimpleSVK (2 * m)) → CSPair := fun keys => (hmax keys).choose
      have hcsStar_max : ∀ keys cs, fibVal keys cs ≤ fibVal keys (csStar keys) :=
        fun keys => (hmax keys).choose_spec
      have : Finite (SimpleSVK (2 * m)) :=
        Finite.of_injective
          (fun s : SimpleSVK (2 * m) => (s.I, s.J, s.vMap, s.wMap))
          (fun _ _ h => SimpleSVK.ext (congrArg Prod.fst h) (congrArg (fun p => p.2.1) h)
            (congrArg (fun p => p.2.2.1) h) (congrArg (fun p => p.2.2.2) h))
      let : Fintype (SimpleSVK (2 * m)) := Fintype.ofFinite _
      have hderand :
          (∑ msk : SimpleMSK N (2 * m) t, (p msk).toReal *
            ∑ cs : CSPair, (csPMF (pk, sk, encKeys, bvOther, junk)
              (advKeys C (le_of_lt (P.C_lt_N lam)) msk) cs).toReal *
              pairAcceptProb msk.A i j (reassocFullCounterfeit
                (ΦS (mkSample (pk, sk, encKeys, bvOther, junk) msk cs)))) ≤
          ∑ msk : SimpleMSK N (2 * m) t, (p msk).toReal *
            pairAcceptProb msk.A i j (reassocFullCounterfeit
              (ΦS (mkSample (pk, sk, encKeys, bvOther, junk) msk
                (csStar (advKeys C (le_of_lt (P.C_lt_N lam)) msk))))) := by
        have hpart1 : (∑ msk : SimpleMSK N (2 * m) t, (p msk).toReal *
              ∑ cs : CSPair, (csPMF (pk, sk, encKeys, bvOther, junk)
                (advKeys C (le_of_lt (P.C_lt_N lam)) msk) cs).toReal *
                pairAcceptProb msk.A i j (reassocFullCounterfeit
                  (ΦS (mkSample (pk, sk, encKeys, bvOther, junk) msk cs)))) =
            ∑ keys : Fin C → SimpleSVK (2 * m),
              ∑ cs : CSPair, (csPMF (pk, sk, encKeys, bvOther, junk) keys cs).toReal *
                fibVal keys cs := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun msk =>
              advKeys C (le_of_lt (P.C_lt_N lam)) msk)
            (t := Finset.univ) (fun _ _ => mem_univ _)]
          refine sum_congr rfl fun keys _ => ?_
          have hrew : ∀ msk ∈ Finset.univ.filter (fun msk : SimpleMSK N (2 * m) t =>
                advKeys C (le_of_lt (P.C_lt_N lam)) msk = keys),
              (p msk).toReal * ∑ cs : CSPair,
                (csPMF (pk, sk, encKeys, bvOther, junk)
                  (advKeys C (le_of_lt (P.C_lt_N lam)) msk) cs).toReal *
                  pairAcceptProb msk.A i j (reassocFullCounterfeit
                    (ΦS (mkSample (pk, sk, encKeys, bvOther, junk) msk cs))) =
              ∑ cs : CSPair, (csPMF (pk, sk, encKeys, bvOther, junk) keys cs).toReal *
                ((p msk).toReal * pairAcceptProb msk.A i j (reassocFullCounterfeit
                  (ΦS (mkSample (pk, sk, encKeys, bvOther, junk) msk cs)))) := by
            intro msk hmsk
            rw [(mem_filter.mp hmsk).2, mul_sum]
            refine sum_congr rfl fun cs _ => by ring
          rw [sum_congr rfl hrew, Finset.sum_comm]
          refine sum_congr rfl fun cs _ => by rw [← mul_sum]
        have hpart2 : (∑ msk : SimpleMSK N (2 * m) t, (p msk).toReal *
              pairAcceptProb msk.A i j (reassocFullCounterfeit
                (ΦS (mkSample (pk, sk, encKeys, bvOther, junk) msk
                  (csStar (advKeys C (le_of_lt (P.C_lt_N lam)) msk)))))) =
            ∑ keys : Fin C → SimpleSVK (2 * m), fibVal keys (csStar keys) := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun msk =>
              advKeys C (le_of_lt (P.C_lt_N lam)) msk)
            (t := Finset.univ) (fun _ _ => mem_univ _)]
          refine sum_congr rfl fun keys _ => sum_congr rfl fun msk hmsk => by
            rw [(mem_filter.mp hmsk).2]
        rw [hpart1, hpart2]
        refine sum_le_sum fun keys _ => ?_
        have hcs_sum : ∑ cs : CSPair,
            (csPMF (pk, sk, encKeys, bvOther, junk) keys cs).toReal = 1 := by
          have h1 : ∑ cs : CSPair, csPMF (pk, sk, encKeys, bvOther, junk) keys cs = 1 := by
            simpa [tsum_fintype] using PMF.tsum_coe (csPMF (pk, sk, encKeys, bvOther, junk) keys)
          rw [← ENNReal.toReal_sum (fun cs _ => PMF.apply_ne_top _ _), h1, ENNReal.toReal_one]
        calc ∑ cs : CSPair, (csPMF (pk, sk, encKeys, bvOther, junk) keys cs).toReal *
              fibVal keys cs
            ≤ ∑ cs : CSPair, (csPMF (pk, sk, encKeys, bvOther, junk) keys cs).toReal *
                fibVal keys (csStar keys) :=
              sum_le_sum fun cs _ => mul_le_mul_of_nonneg_left (hcsStar_max keys cs)
                ENNReal.toReal_nonneg
          _ = fibVal keys (csStar keys) := by rw [← sum_mul, hcs_sum, one_mul]
      refine hderand.trans ?_
      -- Build the `u = 2` `SimpleCounterfeitAdv P` matching the derandomized instance at `lam`.
      let PairRestW : Type :=
        FullVerQuery P Enc Sig lam × Bool × A.W₀ lam ×
          (Fin (A.u lam) → (Fin (2 * m) → Enc.CT lam) × Sig.Sig lam) ×
          ({k : Fin (A.u lam) // k ≠ i ∧ k ≠ j} → Vec (2 * m))
      let : Fintype PairRestW := inferInstance
      have hPR_ne : Nonempty PairRestW := by
        rcases hW₀_ne with ⟨w₀⟩
        exact ⟨((⟨0, hNC⟩, false, 0, fun _ => Classical.arbitrary _, Classical.arbitrary _),
          false, w₀, fun _ => (fun _ => Classical.arbitrary _, Classical.arbitrary _), fun _ => 0)⟩
      let ePair : (FullVerQuery P Enc Sig lam × Bool ×
            ((Fin (A.u lam) → FullNoteBasis P Enc Sig lam) × A.W₀ lam) × Unit) ≃
          ((Fin 2 → Vec (2 * m)) × PairRestW) :=
        { toFun := fun p =>
            (![(p.2.2.1.1 i).1, (p.2.2.1.1 j).1],
             (p.1, p.2.1, p.2.2.1.2, fun k => (p.2.2.1.1 k).2, fun k => (p.2.2.1.1 k.1).1))
          invFun := fun q =>
            (q.2.1, q.2.2.1,
             (fun k =>
               let xk : Vec (2 * m) :=
                 if hki : k = i then q.1 0
                 else if hkj : k = j then q.1 1
                 else q.2.2.2.2.2 ⟨k, hki, hkj⟩
               (xk, (q.2.2.2.2.1 k).1, (q.2.2.2.2.1 k).2),
              q.2.2.2.1),
             ())
          left_inv := fun ⟨qf, vf, ⟨f, w⟩, u0⟩ => by
            cases u0
            refine Prod.ext rfl (Prod.ext rfl (Prod.ext (Prod.ext (funext fun k => ?_) rfl) rfl))
            by_cases hki : k = i
            · subst hki; simp
            · by_cases hkj : k = j
              · subst hkj; simp [hki]
              · simp [hki, hkj]
          right_inv := fun ⟨xs2, qf, vf, w, csOut, restX⟩ => by
            refine Prod.ext (funext fun a => ?_)
              (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun k => ?_)
                (funext fun ⟨k, hki, hkj⟩ => ?_)))))
            · fin_cases a
              · simp
              · simp [ne_of_gt hij]
            · rfl
            · simp [hki, hkj] }
      let q₀ : DistQuery N C (2 * m) := (⟨0, hNC⟩, false, 0)
      let viewK : (Fin C → SimpleSVK (2 * m)) → FullAdvView P Enc Sig A.m_notes lam := fun keys =>
        (corSVKsFromKeys pk encKeys keys, fun r => ((csStar keys).1 r, (csStar keys).2 r))
      let vpK : (Fin C → SimpleSVK (2 * m)) →
          (Fin (2 * m) → Enc.CT lam) → Sig.Sig lam → Bool := fun keys c' σ' =>
        Sig.verify lam pk c' σ' && (findNoteIdx (csStar keys).1 c').isSome
      let routeK : (Fin C → SimpleSVK (2 * m)) →
          (Fin (2 * m) → Enc.CT lam) → Sig.Sig lam → Bool := fun keys c' σ' =>
        vpK keys c' σ' && decide (findNoteIdx (csStar keys).1 c' = some r₀)
      let VothK : (Fin C → SimpleSVK (2 * m)) →
          Fin (N - C) → (Fin (2 * m) → Enc.CT lam) → SubspaceZ2 (2 * m) := fun keys _ c' =>
        match findNoteIdx (csStar keys).1 c' with
        | some r => if r = r₀ then ⊥ else (bvOther r).A
        | none => ⊥
      let WothK : (Fin C → SimpleSVK (2 * m)) →
          Fin (N - C) → (Fin (2 * m) → Enc.CT lam) → SubspaceZ2 (2 * m) := fun keys _ c' =>
        match findNoteIdx (csStar keys).1 c' with
        | some r => if r = r₀ then ⊥ else orthComplement (bvOther r).A
        | none => ⊥
      let OfixK : (Fin C → SimpleSVK (2 * m)) → FullVerQuery P Enc Sig lam → Bool := fun keys =>
        genFullVerOracle (vpK keys) (VothK keys) (WothK keys)
      let eWrap : (DistQuery N C (2 * m) × Bool ×
            FullVerQuery P Enc Sig lam × Bool ×
            ((Fin (A.u lam) → FullNoteBasis P Enc Sig lam) × A.W₀ lam) × Unit) ≃
          (DistQuery N C (2 * m) × Bool × (Fin 2 → Vec (2 * m)) × PairRestW) :=
        Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) ePair)
      have hcircK : ∀ keys : Fin C → SimpleSVK (2 * m),
          ∃ U : ℕ → SimpleCounterfeitState N C m 2 PairRestW →ₗᵢ[ℂ]
            SimpleCounterfeitState N C m 2 PairRestW,
          ∀ (O : DistQuery N C (2 * m) → Bool)
            (ψ : SimpleCounterfeitState N C m 2 PairRestW),
            (((equivUnitary eWrap.symm).trans
                (simFullRun (Aux := Unit) (routeK keys) (OfixK keys)
                  (A.U lam (viewK keys)) (A.T lam) O)).trans
              (equivUnitary eWrap)) ψ = runValue phaseStep U ψ O (A.T lam) := fun keys => by
        have hpc := isPhaseCircuit_equivConj ePair.symm
          (isPhaseCircuit_simFullRun (Aux := Unit) (routeK keys) (OfixK keys)
            (A.U lam (viewK keys)) (A.T lam))
        rcases isPhaseCircuit_exists_runValue hpc with ⟨U, hU⟩
        refine ⟨U, fun O ψ => ?_⟩
        have heq := hU O ψ
        have hEq1 : equivUnitary
            (Equiv.prodCongr (Equiv.refl (DistQuery (P.N lam) (P.C lam) (2 * P.m lam)))
              (Equiv.prodCongr (Equiv.refl Bool) ePair.symm)) = equivUnitary eWrap.symm := by
          apply LinearIsometryEquiv.ext; intro φ; ext ⟨q, v, p⟩; rfl
        have hEq2 : (equivUnitary eWrap.symm).symm = equivUnitary eWrap := by
          apply LinearIsometryEquiv.ext; intro φ; ext ⟨q, v, p⟩
          rw [equivUnitary_symm_apply, equivUnitary_apply]
        rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply] at heq ⊢
        rw [hEq1, hEq2] at heq
        exact heq
      let U_at : (Fin C → SimpleSVK (2 * m)) → ℕ →
          SimpleCounterfeitState N C m 2 PairRestW →ₗᵢ[ℂ]
            SimpleCounterfeitState N C m 2 PairRestW := fun keys => (hcircK keys).choose
      have hU_at : ∀ keys O ψ,
          (((equivUnitary eWrap.symm).trans
              (simFullRun (Aux := Unit) (routeK keys) (OfixK keys)
                (A.U lam (viewK keys)) (A.T lam) O)).trans
            (equivUnitary eWrap)) ψ = runValue phaseStep (U_at keys) ψ O (A.T lam) :=
        fun keys => (hcircK keys).choose_spec
      let E_at : (Fin C → SimpleSVK (2 * m)) →
          EuclideanSpace ℂ (Vec (2 * m)) →ₗᵢ[ℂ] SimpleCounterfeitState N C m 2 PairRestW :=
        fun keys =>
          (((equivUnitary eWrap).toLinearIsometry.comp
            (embedFullInitIso (P := P) (Enc := Enc) (Sig := Sig) q₀)).comp
              (A.E lam (viewK keys))).comp (embedNoteIso r₀ (fun r => (bvOther r).A))
      let : DecidableEq PairRestW := Classical.decEq _
      let B : SimpleCounterfeitAdv P :=
        mkSimpleAdvAt P lam A.T A.T_poly PairRestW (Classical.choice hPR_ne) U_at E_at
      have hwin_eq : ∀ msk : SimpleMSK N (2 * m) t,
          pairAcceptProb msk.A i j (reassocFullCounterfeit
            (ΦS (mkSample (pk, sk, encKeys, bvOther, junk) msk
              (csStar (advKeys C (le_of_lt (P.C_lt_N lam)) msk))))) =
          simpleH1WinProb B lam msk := by
        intro msk
        set keys := advKeys C (le_of_lt (P.C_lt_N lam)) msk
        set s := mkSample (pk, sk, encKeys, bvOther, junk) msk (csStar keys)
        have hB_U : B.U lam keys = U_at keys :=
          mkSimpleAdvAt_U_self P lam A.T A.T_poly PairRestW (Classical.choice hPR_ne) U_at E_at keys
        have hB_E : B.E lam keys = E_at keys :=
          mkSimpleAdvAt_E_self P lam A.T A.T_poly PairRestW (Classical.choice hPR_ne) U_at E_at keys
        have hview_eq : viewS s = viewK keys := by
          dsimp only [viewS, viewK, s, mkSample]
          rw [corSVKsFromKeys_advKeys pk sk encKeys msk]
        have hO_comb : (fun q_f : FullVerQuery P Enc Sig lam =>
            if routeK keys q_f.2.2.2.1 q_f.2.2.2.2 = true then
              oFull (N := N) (C := C) msk.A (q_f.1, q_f.2.1, q_f.2.2.1)
            else OfixK keys q_f) =
            genFullVerOracle (vpS s) (fun _ => VfullS s) (fun _ => WfullS s) := by
          funext ⟨id, isV, v, c', σ'⟩
          dsimp only [routeK, OfixK, vpK, vpS, VothK, WothK, VfullS, WfullS, s, mkSample]
          rw [genFullVerOracle_apply, genFullVerOracle_apply]
          by_cases hvp : (Sig.verify lam pk c' σ' && (findNoteIdx (csStar keys).1 c').isSome) = true
          · simp only [hvp, Bool.true_and, ↓reduceIte]
            by_cases hr0 : findNoteIdx (csStar keys).1 c' = some r₀
            · simp only [hr0, decide_true, ↓reduceIte, Function.update_self,
                SimpleMSK.toBanknoteVectors_A]
              cases isV
              · apply Bool.eq_iff_iff.mpr
                simp only [Bool.false_eq_true, ↓reduceIte, oFull_false_eq_true_iff,
                  subspaceOracle_eq_true, orthComplement_orthComplement]
              · apply Bool.eq_iff_iff.mpr
                simp only [↓reduceIte, oFull_true_eq_true_iff, subspaceOracle_eq_true]
            · simp only [hr0, decide_false, Bool.false_eq_true, ↓reduceIte]
              cases hf : findNoteIdx (csStar keys).1 c' with
              | none => rfl
              | some r =>
                have hne : r ≠ r₀ := fun h => hr0 (by rw [hf, h])
                simp [hne]
          · simp [hvp]
        have hrun_eq : ∀ (q_d : DistQuery N C (2 * m)) (v_d : Bool)
            (xs2 : Fin 2 → Vec (2 * m)) (rw0 : PairRestW),
            (runValue phaseStep (B.U lam keys) (B.E lam keys (subspaceState msk.A))
              (oFull msk.A) (B.T lam)).ofLp (q_d, v_d, xs2, rw0) =
            if q_d = q₀ ∧ v_d = false then
              let p0 := ePair.symm (xs2, rw0)
              (ΦS s).ofLp (p0.1, p0.2.1, p0.2.2.1)
            else 0 := by
          intro q_d v_d xs2 rw0
          rw [hB_U, hB_E]
          change (runValue phaseStep (U_at keys) (E_at keys (subspaceState msk.A))
            (oFull msk.A) (A.T lam)).ofLp (q_d, v_d, xs2, rw0) = _
          rw [← hU_at keys (oFull msk.A) (E_at keys (subspaceState msk.A))]
          have hcancel : (equivUnitary eWrap.symm) (E_at keys (subspaceState msk.A)) =
              embedFullInitIso (P := P) (Enc := Enc) (Sig := Sig) q₀
                (A.E lam (viewK keys) (embedNoteIso r₀ (fun r => (bvOther r).A)
                  (subspaceState msk.A))) := by
            ext p
            dsimp only [E_at, LinearIsometry.comp_apply,
              LinearIsometryEquiv.coe_toLinearIsometry]
            simp [equivUnitary_apply]
          rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, hcancel,
            equivUnitary_apply]
          have heW : eWrap.symm (q_d, v_d, xs2, rw0) =
              (q_d, v_d, (ePair.symm (xs2, rw0)).1, (ePair.symm (xs2, rw0)).2.1,
                (ePair.symm (xs2, rw0)).2.2.1, ()) := by
            rcases h : ePair.symm (xs2, rw0) with ⟨a, b, c, d⟩
            cases d; simp [eWrap, h]
          rw [heW]
          have hsim := simFullRun_apply (Aux := Unit) (routeK keys) (OfixK keys)
            (A.U lam (viewK keys)) (oFull msk.A)
            (A.E lam (viewK keys) (embedNoteIso r₀ (fun r => (bvOther r).A) (subspaceState msk.A)))
            q₀ () (A.T lam) q_d v_d
            (ePair.symm (xs2, rw0)).1 (ePair.symm (xs2, rw0)).2.1
            (ePair.symm (xs2, rw0)).2.2.1 ()
          have hinit_eq : embedFullInitIso (P := P) (Enc := Enc) (Sig := Sig) q₀
              (A.E lam (viewK keys) (embedNoteIso r₀ (fun r => (bvOther r).A)
                (subspaceState msk.A))) =
              WithLp.toLp 2 (fun p =>
                if p.1 = q₀ ∧ p.2.1 = false ∧ p.2.2.2.2.2 = () then
                  (A.E lam (viewK keys) (embedNoteIso r₀ (fun r => (bvOther r).A)
                    (subspaceState msk.A))).ofLp (p.2.2.1, p.2.2.2.1, p.2.2.2.2.1)
                else 0) := by
            ext p; exact embedFullInitIso_apply q₀ _ p
          rw [hinit_eq]
          refine hsim.trans ?_
          have hAeq : (fun r => (s.bv r).A) =
              Function.update (fun r => (bvOther r).A) r₀ msk.A := by
            funext r; by_cases hr : r = r₀
            · subst hr; simp [s, mkSample, SimpleMSK.toBanknoteVectors_A]
            · simp [s, mkSample, hr]
          have hΦeq : runValue phaseStep (A.U lam (viewK keys))
              (A.E lam (viewK keys)
                (embedNoteIso r₀ (fun r => (bvOther r).A) (subspaceState msk.A)))
              (fun q_f => if routeK keys q_f.2.2.2.1 q_f.2.2.2.2 = true then
                oFull (N := N) (C := C) msk.A (q_f.1, q_f.2.1, q_f.2.2.1)
              else OfixK keys q_f) (A.T lam) = ΦS s := by
            dsimp only [ΦS]
            rw [embedNoteIso_subspaceState, ← hAeq, ← hview_eq, hO_comb]
          simp [hΦeq]
        -- Match `simpleH1WinProb B lam msk` with `pairAcceptProb msk.A i j ...`.
        rw [simpleH1WinProb_eq]
        let ΦB : EuclideanSpace ℂ ((Fin 2 → Vec (2 * m)) ×
            (DistQuery N C (2 * m) × Bool × PairRestW)) :=
          reassocMultiState (u := 2)
            (runValue phaseStep (B.U lam keys) (B.E lam keys (subspaceState msk.A))
              (oFull msk.A) (B.T lam))
        have h2prob : fullMultiAcceptProb msk.A ΦB =
            ‖FQMScheme.liftSlotLin (1 : Fin 2) (verAcceptOp msk.A (orthComplement msk.A))
              (FQMScheme.liftSlotLin (0 : Fin 2) (verAcceptOp msk.A (orthComplement msk.A))
                ΦB)‖ ^ 2 :=
          fullMultiAcceptProb_two msk.A ΦB
        rw [show fullMultiAcceptProb msk.A (reassocMultiState
              (runValue phaseStep (B.U lam keys) (B.E lam keys (subspaceState msk.A))
                (oFull msk.A) (B.T lam))) = _ from h2prob,
          EuclideanSpace.norm_sq_eq]
        symm
        conv_lhs => rw [Fintype.sum_prod_type_right]
        have hvanish : ∀ (q_d : DistQuery N C (2 * m)) (v_d : Bool) (rw0 : PairRestW),
            ¬ (q_d = q₀ ∧ v_d = false) →
            ∀ xs2 : Fin 2 → Vec (2 * m),
              (FQMScheme.liftSlotLin (1 : Fin 2) (verAcceptOp msk.A (orthComplement msk.A))
                (FQMScheme.liftSlotLin (0 : Fin 2) (verAcceptOp msk.A (orthComplement msk.A))
                  ΦB)).ofLp (xs2, q_d, v_d, rw0) = 0 := by
          intro q_d v_d rw0 hne xs2
          rw [FQMScheme.liftSlotLin_apply]
          have hz1 : (WithLp.toLp 2 fun x1 : Vec (2 * m) =>
              (FQMScheme.liftSlotLin (0 : Fin 2) (verAcceptOp msk.A (orthComplement msk.A))
                ΦB).ofLp (Function.update xs2 1 x1, q_d, v_d, rw0)) = 0 := by
            ext x1
            change (FQMScheme.liftSlotLin (0 : Fin 2) (verAcceptOp msk.A (orthComplement msk.A))
              ΦB).ofLp (Function.update xs2 1 x1, q_d, v_d, rw0) = 0
            rw [FQMScheme.liftSlotLin_apply]
            have hz0 : (WithLp.toLp 2 fun x0 : Vec (2 * m) =>
                ΦB.ofLp (Function.update (Function.update xs2 1 x1) 0 x0, q_d, v_d, rw0)) = 0 := by
              ext x0
              change ΦB.ofLp (Function.update (Function.update xs2 (1 : Fin 2) x1) (0 : Fin 2) x0,
                q_d, v_d, rw0) = 0
              dsimp only [ΦB]
              rw [reassocMultiState_apply]
              refine (hrun_eq _ _ _ _).trans ?_
              simp [hne]
            rw [hz0, map_zero]; rfl
          rw [hz1, map_zero]; rfl
        have hLHS : ∑ w_all : DistQuery N C (2 * m) × Bool × PairRestW,
              ∑ xs2 : Fin 2 → Vec (2 * m),
                ‖(FQMScheme.liftSlotLin (1 : Fin 2) (verAcceptOp msk.A (orthComplement msk.A))
                  (FQMScheme.liftSlotLin (0 : Fin 2) (verAcceptOp msk.A (orthComplement msk.A))
                    ΦB)).ofLp (xs2, w_all)‖ ^ 2 =
            ∑ rw0 : PairRestW, ∑ xs2 : Fin 2 → Vec (2 * m),
              ‖(FQMScheme.liftSlotLin (1 : Fin 2) (verAcceptOp msk.A (orthComplement msk.A))
                (FQMScheme.liftSlotLin (0 : Fin 2) (verAcceptOp msk.A (orthComplement msk.A))
                  ΦB)).ofLp (xs2, q₀, false, rw0)‖ ^ 2 := by
          rw [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single q₀
            (fun q_d _ hq => by
              rw [Fintype.sum_prod_type]
              exact sum_eq_zero fun v_d _ => sum_eq_zero fun rw0 _ => sum_eq_zero fun xs2 _ => by
                rw [hvanish q_d v_d rw0 (fun h => hq h.1) xs2, norm_zero, sq, mul_zero])
            (fun h => absurd (mem_univ _) h)]
          rw [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single false
            (fun v_d _ hv => sum_eq_zero fun rw0 _ => sum_eq_zero fun xs2 _ => by
              rw [hvanish q₀ v_d rw0 (fun h => hv h.2) xs2, norm_zero, sq, mul_zero])
            (fun h => absurd (mem_univ _) h)]
        rw [hLHS]
        let eBack : ((Fin (A.u lam) → (Fin (2 * m) → Enc.CT lam) × Sig.Sig lam) ×
              (FullVerQuery P Enc Sig lam × Bool × A.W₀ lam) × (Fin (A.u lam) → Vec (2 * m))) ≃
            (PairRestW × (Fin 2 → Vec (2 * m))) :=
          { toFun := fun p =>
              ((p.2.1.1, p.2.1.2.1, p.2.1.2.2, p.1, fun k => p.2.2 k.1), ![p.2.2 i, p.2.2 j])
            invFun := fun q =>
              (q.1.2.2.2.1, (q.1.1, q.1.2.1, q.1.2.2.1), fun k =>
                if hki : k = i then q.2 0
                else if hkj : k = j then q.2 1
                else q.1.2.2.2.2 ⟨k, hki, hkj⟩)
            left_inv := fun ⟨cs, ⟨qf, vf, w⟩, xs⟩ => by
              refine Prod.ext rfl (Prod.ext rfl (funext fun k => ?_))
              by_cases hki : k = i
              · subst hki; simp
              · by_cases hkj : k = j
                · subst hkj; simp [hki]
                · simp [hki, hkj]
            right_inv := fun ⟨⟨qf, vf, w, cs, restX⟩, xs2⟩ => by
              refine Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl
                (funext fun ⟨k, hki, hkj⟩ => by simp [hki, hkj]))))) (funext fun a => ?_)
              fin_cases a
              · simp
              · simp [ne_of_gt hij] }
        rw [← Fintype.sum_prod_type (f := fun p : PairRestW × (Fin 2 → Vec (2 * m)) =>
              ‖(FQMScheme.liftSlotLin (1 : Fin 2) (verAcceptOp msk.A (orthComplement msk.A))
                (FQMScheme.liftSlotLin (0 : Fin 2) (verAcceptOp msk.A (orthComplement msk.A))
                  ΦB)).ofLp (p.2, q₀, false, p.1)‖ ^ 2),
          ← Fintype.sum_equiv eBack _ _ (fun _ => rfl),
          Fintype.sum_prod_type, pairAcceptProb_eq]
        refine sum_congr rfl fun cs _ => ?_
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun ⟨qf, vf, w⟩ _ => ?_
        rw [EuclideanSpace.norm_sq_eq]
        refine sum_congr rfl fun xs _ => ?_
        congr 2
        set L := verAcceptOp msk.A (orthComplement msk.A)
        have hstep0 : ∀ x1 : Vec (2 * m),
            (FQMScheme.liftSlotLin (0 : Fin 2) L ΦB).ofLp
              (Function.update ![xs i, xs j] 1 x1, q₀, false,
                (qf, vf, w, cs, fun k => xs k.1)) =
            (liftSlotVecLin i L (fullNoteSlice (reassocFullCounterfeit (ΦS s)) cs (qf, vf, w))).ofLp
              (Function.update xs j x1) := by
          intro x1
          rw [FQMScheme.liftSlotLin_apply, liftSlotVecLin_apply]
          have h0_eq : Function.update ![xs i, xs j] (1 : Fin 2) x1 (0 : Fin 2) = xs i := rfl
          have hi_eq : Function.update xs j x1 i = xs i := Function.update_of_ne (ne_of_lt hij) _ _
          rw [h0_eq, hi_eq]
          apply congrArg (fun φ => (L φ).ofLp (xs i))
          ext x0
          change ΦB.ofLp
              (Function.update (Function.update ![xs i, xs j] (1 : Fin 2) x1) (0 : Fin 2) x0,
                q₀, false, (qf, vf, w, cs, fun k => xs k.1)) =
            (fullNoteSlice (reassocFullCounterfeit (ΦS s)) cs (qf, vf, w)).ofLp
              (Function.update (Function.update xs j x1) i x0)
          dsimp only [ΦB]
          rw [reassocMultiState_apply, fullNoteSlice_apply, reassocFullCounterfeit_apply]
          refine (hrun_eq _ _ _ _).trans ?_
          simp only [and_self, ↓reduceIte]
          apply congrArg (ΦS s).ofLp
          refine Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun k => ?_) rfl))
          dsimp only [ePair]
          by_cases hki : k = i
          · subst hki; simp
          · by_cases hkj : k = j
            · subst hkj; simp [hki]
            · simp [hki, hkj]
        have he1 : (eBack (cs, (qf, vf, w), xs)).1 = (qf, vf, w, cs, fun k => xs k.1) := rfl
        have he2 : (eBack (cs, (qf, vf, w), xs)).2 = ![xs i, xs j] := rfl
        rw [he1, he2, FQMScheme.liftSlotLin_apply, liftSlotVecLin_apply]
        have h1_eq : (![xs i, xs j] : Fin 2 → Vec (2 * m)) 1 = xs j := rfl
        rw [h1_eq]
        apply congrArg (fun φ => (L φ).ofLp (xs j))
        ext x1
        exact hstep0 x1
      rw [Finset.sum_congr rfl fun msk _ => congrArg ((p msk).toReal * ·) (hwin_eq msk)]
      have hB_exp : (∑ msk : SimpleMSK N (2 * m) t, (p msk).toReal * simpleH1WinProb B lam msk) =
          simpleH1ExpectedWin B lam := by
        rw [simpleH1ExpectedWin_eq, tsum_fintype]
      rw [hB_exp]
      have hres := lemma_h2_h3 B lam hm'
      refine hres.trans_eq ?_
      change ((2 : ℕ) : ℝ) ^ 2 *
          (((2 : ℝ) ^ 24 + 768 ^ 2 * (A.T lam : ℝ) ^ 2) *
            (2 : ℝ)⁻¹ ^ (P.m lam - P.C lam * P.t lam)) = B_pair
      dsimp only [B_pair, m, C, t]
      ring
    rw [hexp_eq]
    have hrest_sum : ∑ rest : Rest, (restPMF rest).toReal = 1 := by
      have h1 : ∑ rest : Rest, restPMF rest = 1 := by
        simpa [tsum_fintype] using PMF.tsum_coe restPMF
      rw [← ENNReal.toReal_sum (fun r _ => PMF.apply_ne_top _ _), h1, ENNReal.toReal_one]
    calc ∑ rest : Rest, (restPMF rest).toReal *
          ∑ msk : SimpleMSK N (2 * m) t, (p msk).toReal *
            ∑ cs : CSPair, (csPMF rest (advKeys C (le_of_lt (P.C_lt_N lam)) msk) cs).toReal *
              pairAcceptProb msk.A i j (reassocFullCounterfeit (ΦS (mkSample rest msk cs)))
        ≤ ∑ rest : Rest, (restPMF rest).toReal * B_pair :=
          sum_le_sum fun rest _ => mul_le_mul_of_nonneg_left (hrest_le rest) ENNReal.toReal_nonneg
      _ = B_pair := by rw [← sum_mul, hrest_sum, one_mul]
  -- Step 3: Combine Step 1 and Step 2 and count `≤ m_notes * u^2` pairs.
  refine hstep1.trans ?_
  calc ∑ r₀ : Fin (A.m_notes lam), ∑ i : Fin (A.u lam), ∑ j : Fin (A.u lam),
        (if i < j then
          ∑ x : FullExpSample P Enc Sig A.m_notes lam,
            (μ x).toReal * pairAcceptProb (x.bv r₀).A i j (reassocFullCounterfeit (ΦS x))
        else 0)
      ≤ ∑ _r₀ : Fin (A.m_notes lam), ∑ _i : Fin (A.u lam), ∑ _j : Fin (A.u lam), B_pair :=
        sum_le_sum fun r₀ _ => sum_le_sum fun i _ => sum_le_sum fun j _ => by
          split_ifs with hij
          · exact hpair_bound r₀ i j hij
          · exact hB_nn
    _ = (A.m_notes lam : ℝ) * (A.u lam : ℝ) ^ 2 * B_pair := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-! ### Quantitative reductions & Theorem `thm:counterfeiting` (`main.tex:626-669`) -/

/-- **Full FQM quantitative counterfeiting reduction (`main.tex:626-669`)**:
combines `h0 → h1` (EUF-CMA), `h1 → h1'` (CPA collision), `h1' → h2` (CPA hybrid),
`h2 → h3_full` (distinguishing game), and `h3_full → h4` (`lemma_h3_h4`). -/
theorem fullFQM_counterfeiting_reduction {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullCounterfeitAdv P Enc Sig) (lam : ℕ)
    (hm' : 8 ≤ P.m lam - P.C lam * P.t lam) :
    fullH0CounterfeitWin A lam ≤
      (((A.T lam + A.u lam + 1 : ℕ) : ℝ) * eufCmaWinProb Sig (fullCounterfeitForger A) lam +
        4 * Real.sqrt ((A.T lam : ℝ) * ((A.T lam + A.u lam + 1 : ℕ) : ℝ) *
          eufCmaWinProb Sig (fullCounterfeitForger A) lam)) +
      (A.m_notes lam : ℝ) ^ 2 * (cpaAdvantage Enc (fullCollisionCPAAdv P Enc) lam : ℝ) +
      ((2 * P.m lam * A.m_notes lam : ℕ) : ℝ) *
        (cpaAdvantage Enc (fullCounterfeitCPAAdv A) lam : ℝ) +
      (A.m_notes lam : ℝ) *
        (2 * ((P.N lam - P.C lam : ℕ) : ℝ) *
          ((125 / 144 : ℝ) ^ (P.t lam / 4) +
            (((P.t lam + 3) / 4 : ℕ) : ℝ) *
              (2 : ℝ) ^ (P.C lam * P.t lam + (P.t lam + 3) / 4) / (2 : ℝ) ^ (P.m lam)) +
        64 * (2 : ℝ)⁻¹ ^ ((P.t lam / 8 + 1) * (P.t lam / 8) / 2) +
        2 * √(((A.T lam + 2 * A.u lam : ℕ) : ℝ) * √(2 * (2 : ℝ)⁻¹ ^ (P.t lam / 8)))) +
      (A.m_notes lam : ℝ) * (A.u lam : ℝ) ^ 2 *
        (4 * (((2 : ℝ) ^ 24 + 768 ^ 2 * (A.T lam : ℝ) ^ 2) *
          (2 : ℝ)⁻¹ ^ (P.m lam - P.C lam * P.t lam))) := by
  have h01 := fullFQM_h0_h1_counterfeit A lam
  have h11' := fullFQM_h1_h1'_counterfeit A lam
  have h1'2 := fullFQM_h1'_h2_counterfeit A lam
  have h23 := fullFQM_h2_h3full_counterfeit A lam
  have h34 := lemma_h3_h4 A lam hm'
  have habs01 := le_abs_self (fullH0CounterfeitWin A lam - fullH1CounterfeitWin A lam)
  have habs11' := le_abs_self (fullH1CounterfeitWin A lam - fullH1'StepCounterfeitWin A lam 0)
  have habs1'2 := le_abs_self (fullH1'StepCounterfeitWin A lam 0 - fullH2CounterfeitWin A lam)
  have habs23 := le_abs_self (fullH2CounterfeitWin A lam - fullH3FullCounterfeitWin A lam)
  linarith

/-- **Full FQM quantitative sabotage reduction (`main.tex:626-669`)**:
combines `h0 → h1` (EUF-CMA), `h1 → h1'` (CPA collision), `h1' → h2` (CPA hybrid),
and `h2 → h3_full` (distinguishing game + zero sabotage in `h3_full`). -/
theorem fullFQM_sabotage_reduction {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullSabotageAdv P Enc Sig) (lam : ℕ) :
    fullH0SabWin A lam ≤
      (((A.T lam + 2 : ℕ) : ℝ) * eufCmaWinProb Sig (fullSabotageForger A) lam +
        4 * Real.sqrt ((A.T lam : ℝ) * ((A.T lam + 2 : ℕ) : ℝ) *
          eufCmaWinProb Sig (fullSabotageForger A) lam)) +
      (A.m_notes lam : ℝ) ^ 2 * (cpaAdvantage Enc (fullCollisionCPAAdv P Enc) lam : ℝ) +
      ((2 * P.m lam * A.m_notes lam : ℕ) : ℝ) *
        (cpaAdvantage Enc (fullSabotageCPAAdv A) lam : ℝ) +
      (A.m_notes lam : ℝ) *
        (2 * ((P.N lam - P.C lam : ℕ) : ℝ) *
          ((125 / 144 : ℝ) ^ (P.t lam / 4) +
            (((P.t lam + 3) / 4 : ℕ) : ℝ) *
              (2 : ℝ) ^ (P.C lam * P.t lam + (P.t lam + 3) / 4) / (2 : ℝ) ^ (P.m lam)) +
        64 * (2 : ℝ)⁻¹ ^ ((P.t lam / 8 + 1) * (P.t lam / 8) / 2) +
        2 * √(((A.T lam + 4 : ℕ) : ℝ) * √(2 * (2 : ℝ)⁻¹ ^ (P.t lam / 8)))) := by
  have h01 := fullFQM_h0_h1_sabotage A lam
  have h11' := fullFQM_h1_h1'_sabotage A lam
  have h1'2 := fullFQM_h1'_h2_sabotage A lam
  have h23 := fullFQM_h2_h3full_sabotage A lam
  have habs01 := le_abs_self (fullH0SabWin A lam - fullH1SabWin A lam)
  have habs11' := le_abs_self (fullH1SabWin A lam - fullH1'StepSabWin A lam 0)
  have habs1'2 := le_abs_self (fullH1'StepSabWin A lam 0 - fullH2SabWin A lam)
  linarith

private theorem negligible_fullDistBound (P : SimpleParams)
    (M Q : ℕ → ℕ) (hM : Cslib.PolynomiallyBounded M) (hQ : Cslib.PolynomiallyBounded Q) :
    Negligible (fun l => Real.toNNReal
      ((M l : ℝ) *
        (2 * ((P.N l - P.C l : ℕ) : ℝ) *
          ((125 / 144 : ℝ) ^ (P.t l / 4) +
            (((P.t l + 3) / 4 : ℕ) : ℝ) *
              (2 : ℝ) ^ (P.C l * P.t l + (P.t l + 3) / 4) / (2 : ℝ) ^ (P.m l)) +
        64 * (2 : ℝ)⁻¹ ^ ((P.t l / 8 + 1) * (P.t l / 8) / 2) +
        2 * √((Q l : ℝ) * √(2 * (2 : ℝ)⁻¹ ^ (P.t l / 8)))))) := by
  have hgeom1 : Negligible (fun l : ℕ => ((125 / 144 : ℝ≥0)) ^ (l / 4)) :=
    (negligible_geometric (ratio := (125 / 144 : ℝ≥0)) (by norm_num)).div_const (by omega)
  have hgeom2 : Negligible (fun l : ℕ => ((2 : ℝ≥0)⁻¹) ^ (l / 4)) :=
    (negligible_geometric (ratio := (2 : ℝ≥0)⁻¹) (by norm_num)).div_const (by omega)
  have hgeom3 : Negligible (fun l : ℕ => ((2 : ℝ≥0)⁻¹) ^ (l / 8)) :=
    (negligible_geometric (ratio := (2 : ℝ≥0)⁻¹) (by norm_num)).div_const (by omega)
  have hsqrt4 : Negligible (fun l : ℕ => NNReal.sqrt (NNReal.sqrt (((2 : ℝ≥0)⁻¹) ^ (l / 8)))) :=
    hgeom3.sqrt.sqrt
  have hp1 : Cslib.PolynomiallyBounded (fun l => M l * (2 * P.N l)) :=
    Cslib.PolynomiallyBounded.mul hM
      (Cslib.PolynomiallyBounded.mul (Cslib.PolynomiallyBounded.const 2) P.N_poly)
  have hp2 : Cslib.PolynomiallyBounded (fun l => M l * (4 * P.N l * (P.m l + 1))) :=
    Cslib.PolynomiallyBounded.mul hM
      (Cslib.PolynomiallyBounded.mul
        (Cslib.PolynomiallyBounded.mul (Cslib.PolynomiallyBounded.const 4) P.N_poly)
        (Cslib.PolynomiallyBounded.add P.m_poly (Cslib.PolynomiallyBounded.const 1)))
  have hp3 : Cslib.PolynomiallyBounded (fun l => M l * 64) :=
    Cslib.PolynomiallyBounded.mul hM (Cslib.PolynomiallyBounded.const 64)
  have hp4 : Cslib.PolynomiallyBounded (fun l => M l * (4 * (Q l + 1))) :=
    Cslib.PolynomiallyBounded.mul hM
      (Cslib.PolynomiallyBounded.mul (Cslib.PolynomiallyBounded.const 4)
        (Cslib.PolynomiallyBounded.add hQ (Cslib.PolynomiallyBounded.const 1)))
  have hdom : Negligible (fun l =>
      ((M l * (2 * P.N l) : ℕ) : ℝ≥0) * ((125 / 144 : ℝ≥0)) ^ (l / 4) +
      ((M l * (4 * P.N l * (P.m l + 1)) : ℕ) : ℝ≥0) * ((2 : ℝ≥0)⁻¹) ^ (l / 4) +
      ((M l * 64 : ℕ) : ℝ≥0) * ((2 : ℝ≥0)⁻¹) ^ (l / 8) +
      ((M l * (4 * (Q l + 1)) : ℕ) : ℝ≥0) *
        NNReal.sqrt (NNReal.sqrt (((2 : ℝ≥0)⁻¹) ^ (l / 8)))) :=
    (((hgeom1.polynomiallyBounded_mul hp1).add
      (hgeom2.polynomiallyBounded_mul hp2)).add
      (hgeom3.polynomiallyBounded_mul hp3)).add
      (hsqrt4.polynomiallyBounded_mul hp4)
  refine negligible_of_eventually_le hdom ?_
  rw [Filter.EventuallyLE, Filter.eventually_atTop]
  refine ⟨16, fun l hl => ?_⟩
  rw [Real.toNNReal_le_iff_le_coe]
  have ht_ge : l ≤ P.t l := P.ht_ge l
  have hm_ge : 8 * P.t l ≤ P.m l := P.ht l
  have hCt_le : 2 * (P.C l * P.t l) ≤ P.m l := P.hCt l
  have hterm1 : (125 / 144 : ℝ) ^ (P.t l / 4) ≤ (125 / 144 : ℝ) ^ (l / 4) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.div_le_div_right ht_ge)
  have hterm2 : (((P.t l + 3) / 4 : ℕ) : ℝ) *
      (2 : ℝ) ^ (P.C l * P.t l + (P.t l + 3) / 4) / (2 : ℝ) ^ (P.m l) ≤
      2 * ((P.m l + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (l / 4) := by
    have hexp_le : P.C l * P.t l + (P.t l + 3) / 4 + l / 4 ≤ P.m l := by omega
    have hpow : (2 : ℝ) ^ (P.C l * P.t l + (P.t l + 3) / 4) / (2 : ℝ) ^ (P.m l) ≤
        (2 : ℝ)⁻¹ ^ (l / 4) := by
      rw [inv_pow, div_le_iff₀ (by positivity)]
      have hmul : (2 : ℝ) ^ (P.C l * P.t l + (P.t l + 3) / 4) * (2 : ℝ) ^ (l / 4) ≤
          (2 : ℝ) ^ (P.m l) := by
        rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) hexp_le
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (l / 4) := by positivity
      calc (2 : ℝ) ^ (P.C l * P.t l + (P.t l + 3) / 4)
          = ((2 : ℝ) ^ (P.C l * P.t l + (P.t l + 3) / 4) * (2 : ℝ) ^ (l / 4)) *
              ((2 : ℝ) ^ (l / 4))⁻¹ := by field_simp
        _ ≤ (2 : ℝ) ^ (P.m l) * ((2 : ℝ) ^ (l / 4))⁻¹ :=
            mul_le_mul_of_nonneg_right hmul (by positivity)
        _ = ((2 : ℝ) ^ (l / 4))⁻¹ * (2 : ℝ) ^ (P.m l) := mul_comm _ _
    have hcoeff : (((P.t l + 3) / 4 : ℕ) : ℝ) ≤ 2 * ((P.m l + 1 : ℕ) : ℝ) := by
      have : (P.t l + 3) / 4 ≤ 2 * (P.m l + 1) := by omega
      exact_mod_cast this
    calc (((P.t l + 3) / 4 : ℕ) : ℝ) *
          (2 : ℝ) ^ (P.C l * P.t l + (P.t l + 3) / 4) / (2 : ℝ) ^ (P.m l)
        = (((P.t l + 3) / 4 : ℕ) : ℝ) *
          ((2 : ℝ) ^ (P.C l * P.t l + (P.t l + 3) / 4) / (2 : ℝ) ^ (P.m l)) := by ring
      _ ≤ (2 * ((P.m l + 1 : ℕ) : ℝ)) * (2 : ℝ)⁻¹ ^ (l / 4) :=
          mul_le_mul hcoeff hpow (by positivity) (by positivity)
  have hterm3 : (2 : ℝ)⁻¹ ^ ((P.t l / 8 + 1) * (P.t l / 8) / 2) ≤ (2 : ℝ)⁻¹ ^ (l / 8) := by
    have hq8 : 2 ≤ P.t l / 8 := by omega
    have hquad : l / 8 ≤ (P.t l / 8 + 1) * (P.t l / 8) / 2 := by
      have h1 : 2 * (P.t l / 8) ≤ (P.t l / 8 + 1) * (P.t l / 8) :=
        Nat.mul_le_mul_right (P.t l / 8) (by omega)
      omega
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hquad
  have hterm4 : 2 * √((Q l : ℝ) * √(2 * (2 : ℝ)⁻¹ ^ (P.t l / 8))) ≤
      4 * ((Q l : ℝ) + 1) * √(√((2 : ℝ)⁻¹ ^ (l / 8))) := by
    have hpow_le : (2 : ℝ)⁻¹ ^ (P.t l / 8) ≤ (2 : ℝ)⁻¹ ^ (l / 8) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.div_le_div_right ht_ge)
    have h2_le : √(2 * (2 : ℝ)⁻¹ ^ (P.t l / 8)) ≤ 2 * √((2 : ℝ)⁻¹ ^ (l / 8)) := by
      rw [Real.sqrt_mul (by norm_num)]
      have hsqrt2 : √(2 : ℝ) ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
      exact mul_le_mul hsqrt2 (Real.sqrt_le_sqrt hpow_le) (Real.sqrt_nonneg _) (by norm_num)
    have hQ_le : √((Q l : ℝ) * 2) ≤ 2 * ((Q l : ℝ) + 1) := by
      rw [Real.sqrt_le_iff]; constructor <;> nlinarith
    calc 2 * √((Q l : ℝ) * √(2 * (2 : ℝ)⁻¹ ^ (P.t l / 8)))
        ≤ 2 * √((Q l : ℝ) * (2 * √((2 : ℝ)⁻¹ ^ (l / 8)))) := by gcongr
      _ = 2 * (√((Q l : ℝ) * 2) * √(√((2 : ℝ)⁻¹ ^ (l / 8)))) := by
          rw [← mul_assoc, Real.sqrt_mul (by positivity)]
      _ ≤ 2 * (2 * ((Q l : ℝ) + 1) * √(√((2 : ℝ)⁻¹ ^ (l / 8)))) := by gcongr
      _ = 4 * ((Q l : ℝ) + 1) * √(√((2 : ℝ)⁻¹ ^ (l / 8))) := by ring
  have hNC : ((P.N l - P.C l : ℕ) : ℝ) ≤ (P.N l : ℝ) := by
    exact_mod_cast Nat.sub_le (P.N l) (P.C l)
  have hinner :
      2 * ((P.N l - P.C l : ℕ) : ℝ) *
          ((125 / 144 : ℝ) ^ (P.t l / 4) +
            (((P.t l + 3) / 4 : ℕ) : ℝ) *
              (2 : ℝ) ^ (P.C l * P.t l + (P.t l + 3) / 4) / (2 : ℝ) ^ (P.m l)) +
        64 * (2 : ℝ)⁻¹ ^ ((P.t l / 8 + 1) * (P.t l / 8) / 2) +
        2 * √((Q l : ℝ) * √(2 * (2 : ℝ)⁻¹ ^ (P.t l / 8))) ≤
      (2 * (P.N l : ℝ)) * (125 / 144 : ℝ) ^ (l / 4) +
        (4 * (P.N l : ℝ) * ((P.m l : ℝ) + 1)) * (2 : ℝ)⁻¹ ^ (l / 4) +
        64 * (2 : ℝ)⁻¹ ^ (l / 8) +
        (4 * ((Q l : ℝ) + 1)) * √(√((2 : ℝ)⁻¹ ^ (l / 8))) := by
    have h1 : 2 * ((P.N l - P.C l : ℕ) : ℝ) * (125 / 144 : ℝ) ^ (P.t l / 4) ≤
        2 * (P.N l : ℝ) * (125 / 144 : ℝ) ^ (l / 4) :=
      mul_le_mul (by linarith) hterm1 (by positivity) (by positivity)
    have h2 : 2 * ((P.N l - P.C l : ℕ) : ℝ) *
        ((((P.t l + 3) / 4 : ℕ) : ℝ) *
          (2 : ℝ) ^ (P.C l * P.t l + (P.t l + 3) / 4) / (2 : ℝ) ^ (P.m l)) ≤
        4 * (P.N l : ℝ) * ((P.m l : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (l / 4) := by
      calc 2 * ((P.N l - P.C l : ℕ) : ℝ) *
            ((((P.t l + 3) / 4 : ℕ) : ℝ) *
              (2 : ℝ) ^ (P.C l * P.t l + (P.t l + 3) / 4) / (2 : ℝ) ^ (P.m l))
          ≤ 2 * (P.N l : ℝ) * (2 * ((P.m l + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (l / 4)) :=
            mul_le_mul (by linarith) hterm2 (by positivity) (by positivity)
        _ = 4 * (P.N l : ℝ) * ((P.m l : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (l / 4) := by push_cast; ring
    have h3 : 64 * (2 : ℝ)⁻¹ ^ ((P.t l / 8 + 1) * (P.t l / 8) / 2) ≤
        64 * (2 : ℝ)⁻¹ ^ (l / 8) := mul_le_mul_of_nonneg_left hterm3 (by norm_num)
    linarith
  have hmul := mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg (M l))
  refine hmul.trans (le_of_eq ?_)
  push_cast
  ring

/-- **Theorem `thm:counterfeiting` (Counterfeiting security, `main.tex:626-669`)**:
for any `SimpleParams` `P`, any `SymEncSchemeFQM` `Enc`, any `SignatureSchemeFQM` `Sig`, and any
polynomial-query counterfeiting adversary `A`, if `Sig` resists EUF-CMA forgery by
`fullCounterfeitForger A` and `Enc` resists CPA distinguishing by `fullCollisionCPAAdv P Enc` and
`fullCounterfeitCPAAdv A`, then `fullH0CounterfeitWin A` is negligible. -/
theorem fullFQM_secure_counterfeiting {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullCounterfeitAdv P Enc Sig)
    (hSig : Negligible (fun lam => Real.toNNReal (eufCmaWinProb Sig (fullCounterfeitForger A) lam)))
    (hEncColl : Negligible (cpaAdvantage Enc (fullCollisionCPAAdv P Enc)))
    (hEncCPA : Negligible (cpaAdvantage Enc (fullCounterfeitCPAAdv A))) :
    Negligible (fun lam => Real.toNNReal (fullH0CounterfeitWin A lam)) := by
  have hTu1 : Cslib.PolynomiallyBounded (fun lam => A.T lam + A.u lam + 1) :=
    Cslib.PolynomiallyBounded.add (Cslib.PolynomiallyBounded.add A.T_poly A.u_poly)
      (Cslib.PolynomiallyBounded.const 1)
  have hSig1 : Negligible (fun lam =>
      ((A.T lam + A.u lam + 1 : ℕ) : ℝ≥0) *
        Real.toNNReal (eufCmaWinProb Sig (fullCounterfeitForger A) lam)) :=
    hSig.polynomiallyBounded_mul hTu1
  have hSig2 : Negligible (fun lam =>
      ((4 : ℕ) : ℝ≥0) *
        NNReal.sqrt (((A.T lam * (A.T lam + A.u lam + 1) : ℕ) : ℝ≥0) *
          Real.toNNReal (eufCmaWinProb Sig (fullCounterfeitForger A) lam))) :=
    ((hSig.polynomiallyBounded_mul
      (Cslib.PolynomiallyBounded.mul A.T_poly hTu1)).sqrt).polynomiallyBounded_mul
        (Cslib.PolynomiallyBounded.const 4)
  have hColl : Negligible (fun lam =>
      ((A.m_notes lam * A.m_notes lam : ℕ) : ℝ≥0) *
        cpaAdvantage Enc (fullCollisionCPAAdv P Enc) lam) :=
    hEncColl.polynomiallyBounded_mul (Cslib.PolynomiallyBounded.mul A.m_notes_poly A.m_notes_poly)
  have hCPA : Negligible (fun lam =>
      ((2 * P.m lam * A.m_notes lam : ℕ) : ℝ≥0) *
        cpaAdvantage Enc (fullCounterfeitCPAAdv A) lam) :=
    hEncCPA.polynomiallyBounded_mul
      (Cslib.PolynomiallyBounded.mul
        (Cslib.PolynomiallyBounded.mul (Cslib.PolynomiallyBounded.const 2) P.m_poly)
        A.m_notes_poly)
  have hDist := negligible_fullDistBound P A.m_notes (fun lam => A.T lam + 2 * A.u lam)
    A.m_notes_poly
    (Cslib.PolynomiallyBounded.add A.T_poly
      (Cslib.PolynomiallyBounded.mul (Cslib.PolynomiallyBounded.const 2) A.u_poly))
  have hH34 : Negligible (fun lam =>
      ((A.m_notes lam * (A.u lam * A.u lam) *
          (4 * (2 ^ 24 + 768 ^ 2 * (A.T lam * A.T lam))) : ℕ) : ℝ≥0) *
        ((2 : ℝ≥0)⁻¹) ^ lam) := by
    have hgeom : Negligible (fun lam : ℕ => ((2 : ℝ≥0)⁻¹) ^ lam) :=
      negligible_geometric (ratio := (2 : ℝ≥0)⁻¹) (by norm_num)
    have hpoly : Cslib.PolynomiallyBounded
        (fun lam => A.m_notes lam * (A.u lam * A.u lam) *
          (4 * (2 ^ 24 + 768 ^ 2 * (A.T lam * A.T lam)))) :=
      Cslib.PolynomiallyBounded.mul
        (Cslib.PolynomiallyBounded.mul A.m_notes_poly
          (Cslib.PolynomiallyBounded.mul A.u_poly A.u_poly))
        (Cslib.PolynomiallyBounded.mul (Cslib.PolynomiallyBounded.const 4)
          (Cslib.PolynomiallyBounded.add (Cslib.PolynomiallyBounded.const _)
            (Cslib.PolynomiallyBounded.mul (Cslib.PolynomiallyBounded.const _)
              (Cslib.PolynomiallyBounded.mul A.T_poly A.T_poly))))
    exact hgeom.polynomiallyBounded_mul hpoly
  have hdom := (((((hSig1.add hSig2).add hColl).add hCPA).add hDist).add hH34)
  refine negligible_of_eventually_le hdom ?_
  rw [Filter.EventuallyLE, Filter.eventually_atTop]
  refine ⟨2, fun lam hlam => ?_⟩
  have hm'_ge : 4 * lam ≤ P.m lam - P.C lam * P.t lam := by
    have h1 := P.hCt lam; have h2 := P.ht lam; have h3 := P.ht_ge lam; omega
  have hm'8 : 8 ≤ P.m lam - P.C lam * P.t lam := by omega
  rw [Real.toNNReal_le_iff_le_coe]
  refine (fullFQM_counterfeiting_reduction A lam hm'8).trans ?_
  have hpow : (2 : ℝ)⁻¹ ^ (P.m lam - P.C lam * P.t lam) ≤ (2 : ℝ)⁻¹ ^ lam :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have heuf_nn : 0 ≤ eufCmaWinProb Sig (fullCounterfeitForger A) lam := by
    rw [eufCmaWinProb_eq]; exact NNReal.coe_nonneg _
  have hterm_sig1 : ((A.T lam + A.u lam + 1 : ℕ) : ℝ) *
      eufCmaWinProb Sig (fullCounterfeitForger A) lam ≤
      (((A.T lam + A.u lam + 1 : ℕ) : ℝ≥0) *
        Real.toNNReal (eufCmaWinProb Sig (fullCounterfeitForger A) lam) : ℝ) := by
    push_cast; rw [Real.coe_toNNReal _ heuf_nn]
  have hterm_sig2 : 4 * Real.sqrt ((A.T lam : ℝ) * ((A.T lam + A.u lam + 1 : ℕ) : ℝ) *
      eufCmaWinProb Sig (fullCounterfeitForger A) lam) ≤
      (((4 : ℕ) : ℝ≥0) *
        NNReal.sqrt (((A.T lam * (A.T lam + A.u lam + 1) : ℕ) : ℝ≥0) *
          Real.toNNReal (eufCmaWinProb Sig (fullCounterfeitForger A) lam)) : ℝ) := by
    push_cast; rw [Real.coe_toNNReal _ heuf_nn, mul_assoc]
  have hterm_coll : (A.m_notes lam : ℝ) ^ 2 *
      (cpaAdvantage Enc (fullCollisionCPAAdv P Enc) lam : ℝ) =
      (((A.m_notes lam * A.m_notes lam : ℕ) : ℝ≥0) *
        cpaAdvantage Enc (fullCollisionCPAAdv P Enc) lam : ℝ) := by
    push_cast; ring
  have hterm_dist : (A.m_notes lam : ℝ) *
        (2 * ((P.N lam - P.C lam : ℕ) : ℝ) *
          ((125 / 144 : ℝ) ^ (P.t lam / 4) +
            (((P.t lam + 3) / 4 : ℕ) : ℝ) *
              (2 : ℝ) ^ (P.C lam * P.t lam + (P.t lam + 3) / 4) / (2 : ℝ) ^ (P.m lam)) +
        64 * (2 : ℝ)⁻¹ ^ ((P.t lam / 8 + 1) * (P.t lam / 8) / 2) +
        2 * √(((A.T lam + 2 * A.u lam : ℕ) : ℝ) * √(2 * (2 : ℝ)⁻¹ ^ (P.t lam / 8)))) ≤
      (Real.toNNReal ((A.m_notes lam : ℝ) *
        (2 * ((P.N lam - P.C lam : ℕ) : ℝ) *
          ((125 / 144 : ℝ) ^ (P.t lam / 4) +
            (((P.t lam + 3) / 4 : ℕ) : ℝ) *
              (2 : ℝ) ^ (P.C lam * P.t lam + (P.t lam + 3) / 4) / (2 : ℝ) ^ (P.m lam)) +
        64 * (2 : ℝ)⁻¹ ^ ((P.t lam / 8 + 1) * (P.t lam / 8) / 2) +
        2 * √(((A.T lam + 2 * A.u lam : ℕ) : ℝ) * √(2 * (2 : ℝ)⁻¹ ^ (P.t lam / 8))))) : ℝ) :=
    Real.le_coe_toNNReal _
  have hterm_h34 : (A.m_notes lam : ℝ) * (A.u lam : ℝ) ^ 2 *
        (4 * (((2 : ℝ) ^ 24 + 768 ^ 2 * (A.T lam : ℝ) ^ 2) *
          (2 : ℝ)⁻¹ ^ (P.m lam - P.C lam * P.t lam))) ≤
      (((A.m_notes lam * (A.u lam * A.u lam) *
          (4 * (2 ^ 24 + 768 ^ 2 * (A.T lam * A.T lam))) : ℕ) : ℝ≥0) *
        ((2 : ℝ≥0)⁻¹) ^ lam : ℝ) := by
    calc (A.m_notes lam : ℝ) * (A.u lam : ℝ) ^ 2 *
          (4 * (((2 : ℝ) ^ 24 + 768 ^ 2 * (A.T lam : ℝ) ^ 2) *
            (2 : ℝ)⁻¹ ^ (P.m lam - P.C lam * P.t lam)))
        ≤ (A.m_notes lam : ℝ) * (A.u lam : ℝ) ^ 2 *
          (4 * (((2 : ℝ) ^ 24 + 768 ^ 2 * (A.T lam : ℝ) ^ 2) * (2 : ℝ)⁻¹ ^ lam)) := by gcongr
      _ = (((A.m_notes lam * (A.u lam * A.u lam) *
            (4 * (2 ^ 24 + 768 ^ 2 * (A.T lam * A.T lam))) : ℕ) : ℝ≥0) *
          ((2 : ℝ≥0)⁻¹) ^ lam : ℝ) := by push_cast; ring
  change _ ≤
    (((A.T lam + A.u lam + 1 : ℕ) : ℝ≥0) *
      Real.toNNReal (eufCmaWinProb Sig (fullCounterfeitForger A) lam) : ℝ) +
    (((4 : ℕ) : ℝ≥0) *
      NNReal.sqrt (((A.T lam * (A.T lam + A.u lam + 1) : ℕ) : ℝ≥0) *
        Real.toNNReal (eufCmaWinProb Sig (fullCounterfeitForger A) lam)) : ℝ) +
    (((A.m_notes lam * A.m_notes lam : ℕ) : ℝ≥0) *
      cpaAdvantage Enc (fullCollisionCPAAdv P Enc) lam : ℝ) +
    (((2 * P.m lam * A.m_notes lam : ℕ) : ℝ≥0) *
      cpaAdvantage Enc (fullCounterfeitCPAAdv A) lam : ℝ) +
    (Real.toNNReal ((A.m_notes lam : ℝ) *
      (2 * ((P.N lam - P.C lam : ℕ) : ℝ) *
        ((125 / 144 : ℝ) ^ (P.t lam / 4) +
          (((P.t lam + 3) / 4 : ℕ) : ℝ) *
            (2 : ℝ) ^ (P.C lam * P.t lam + (P.t lam + 3) / 4) / (2 : ℝ) ^ (P.m lam)) +
      64 * (2 : ℝ)⁻¹ ^ ((P.t lam / 8 + 1) * (P.t lam / 8) / 2) +
      2 * √(((A.T lam + 2 * A.u lam : ℕ) : ℝ) * √(2 * (2 : ℝ)⁻¹ ^ (P.t lam / 8))))) : ℝ) +
    (((A.m_notes lam * (A.u lam * A.u lam) *
        (4 * (2 ^ 24 + 768 ^ 2 * (A.T lam * A.T lam))) : ℕ) : ℝ≥0) *
      ((2 : ℝ≥0)⁻¹) ^ lam : ℝ)
  have hterm_cpa : ((2 * P.m lam * A.m_notes lam : ℕ) : ℝ) *
      (cpaAdvantage Enc (fullCounterfeitCPAAdv A) lam : ℝ) =
      (((2 * P.m lam * A.m_notes lam : ℕ) : ℝ≥0) *
        cpaAdvantage Enc (fullCounterfeitCPAAdv A) lam : ℝ) := by push_cast; ring
  exact add_le_add
    (add_le_add
      (add_le_add
        (add_le_add (add_le_add hterm_sig1 hterm_sig2) (le_of_eq hterm_coll))
        (le_of_eq hterm_cpa))
      hterm_dist)
    hterm_h34

/-- **Theorem `thm:counterfeiting` (Sabotage security, `main.tex:626-669`)**:
for any `SimpleParams` `P`, any `SymEncSchemeFQM` `Enc`, any `SignatureSchemeFQM` `Sig`, and any
polynomial-query sabotage adversary `A`, if `Sig` resists EUF-CMA forgery by `fullSabotageForger A`
and `Enc` resists CPA distinguishing by `fullCollisionCPAAdv P Enc` and `fullSabotageCPAAdv A`,
then `fullH0SabWin A` is negligible. -/
theorem fullFQM_secure_sabotage {P : SimpleParams}
    {Enc : SymEncSchemeFQM (fun lam => Vec (2 * P.m lam))}
    {Sig : SignatureSchemeFQM (fun lam => Fin (2 * P.m lam) → Enc.CT lam)}
    (A : FullSabotageAdv P Enc Sig)
    (hSig : Negligible (fun lam => Real.toNNReal (eufCmaWinProb Sig (fullSabotageForger A) lam)))
    (hEncColl : Negligible (cpaAdvantage Enc (fullCollisionCPAAdv P Enc)))
    (hEncCPA : Negligible (cpaAdvantage Enc (fullSabotageCPAAdv A))) :
    Negligible (fun lam => Real.toNNReal (fullH0SabWin A lam)) := by
  have hT2 : Cslib.PolynomiallyBounded (fun lam => A.T lam + 2) :=
    Cslib.PolynomiallyBounded.add A.T_poly (Cslib.PolynomiallyBounded.const 2)
  have hSig1 : Negligible (fun lam =>
      ((A.T lam + 2 : ℕ) : ℝ≥0) *
        Real.toNNReal (eufCmaWinProb Sig (fullSabotageForger A) lam)) :=
    hSig.polynomiallyBounded_mul hT2
  have hSig2 : Negligible (fun lam =>
      ((4 : ℕ) : ℝ≥0) *
        NNReal.sqrt (((A.T lam * (A.T lam + 2) : ℕ) : ℝ≥0) *
          Real.toNNReal (eufCmaWinProb Sig (fullSabotageForger A) lam))) :=
    ((hSig.polynomiallyBounded_mul
      (Cslib.PolynomiallyBounded.mul A.T_poly hT2)).sqrt).polynomiallyBounded_mul
        (Cslib.PolynomiallyBounded.const 4)
  have hColl : Negligible (fun lam =>
      ((A.m_notes lam * A.m_notes lam : ℕ) : ℝ≥0) *
        cpaAdvantage Enc (fullCollisionCPAAdv P Enc) lam) :=
    hEncColl.polynomiallyBounded_mul (Cslib.PolynomiallyBounded.mul A.m_notes_poly A.m_notes_poly)
  have hCPA : Negligible (fun lam =>
      ((2 * P.m lam * A.m_notes lam : ℕ) : ℝ≥0) *
        cpaAdvantage Enc (fullSabotageCPAAdv A) lam) :=
    hEncCPA.polynomiallyBounded_mul
      (Cslib.PolynomiallyBounded.mul
        (Cslib.PolynomiallyBounded.mul (Cslib.PolynomiallyBounded.const 2) P.m_poly)
        A.m_notes_poly)
  have hDist := negligible_fullDistBound P A.m_notes (fun lam => A.T lam + 4)
    A.m_notes_poly (Cslib.PolynomiallyBounded.add A.T_poly (Cslib.PolynomiallyBounded.const 4))
  have hdom := ((((hSig1.add hSig2).add hColl).add hCPA).add hDist)
  refine negligible_of_le hdom fun lam => ?_
  rw [Real.toNNReal_le_iff_le_coe]
  refine (fullFQM_sabotage_reduction A lam).trans ?_
  have heuf_nn : 0 ≤ eufCmaWinProb Sig (fullSabotageForger A) lam := by
    rw [eufCmaWinProb_eq]; exact NNReal.coe_nonneg _
  have hterm_sig1 : ((A.T lam + 2 : ℕ) : ℝ) *
      eufCmaWinProb Sig (fullSabotageForger A) lam ≤
      (((A.T lam + 2 : ℕ) : ℝ≥0) *
        Real.toNNReal (eufCmaWinProb Sig (fullSabotageForger A) lam) : ℝ) := by
    push_cast; rw [Real.coe_toNNReal _ heuf_nn]
  have hterm_sig2 : 4 * Real.sqrt ((A.T lam : ℝ) * ((A.T lam + 2 : ℕ) : ℝ) *
      eufCmaWinProb Sig (fullSabotageForger A) lam) ≤
      (((4 : ℕ) : ℝ≥0) *
        NNReal.sqrt (((A.T lam * (A.T lam + 2) : ℕ) : ℝ≥0) *
          Real.toNNReal (eufCmaWinProb Sig (fullSabotageForger A) lam)) : ℝ) := by
    push_cast; rw [Real.coe_toNNReal _ heuf_nn, mul_assoc]
  have hterm_coll : (A.m_notes lam : ℝ) ^ 2 *
      (cpaAdvantage Enc (fullCollisionCPAAdv P Enc) lam : ℝ) =
      (((A.m_notes lam * A.m_notes lam : ℕ) : ℝ≥0) *
        cpaAdvantage Enc (fullCollisionCPAAdv P Enc) lam : ℝ) := by
    push_cast; ring
  have hterm_dist : (A.m_notes lam : ℝ) *
        (2 * ((P.N lam - P.C lam : ℕ) : ℝ) *
          ((125 / 144 : ℝ) ^ (P.t lam / 4) +
            (((P.t lam + 3) / 4 : ℕ) : ℝ) *
              (2 : ℝ) ^ (P.C lam * P.t lam + (P.t lam + 3) / 4) / (2 : ℝ) ^ (P.m lam)) +
        64 * (2 : ℝ)⁻¹ ^ ((P.t lam / 8 + 1) * (P.t lam / 8) / 2) +
        2 * √(((A.T lam + 4 : ℕ) : ℝ) * √(2 * (2 : ℝ)⁻¹ ^ (P.t lam / 8)))) ≤
      (Real.toNNReal ((A.m_notes lam : ℝ) *
        (2 * ((P.N lam - P.C lam : ℕ) : ℝ) *
          ((125 / 144 : ℝ) ^ (P.t lam / 4) +
            (((P.t lam + 3) / 4 : ℕ) : ℝ) *
              (2 : ℝ) ^ (P.C lam * P.t lam + (P.t lam + 3) / 4) / (2 : ℝ) ^ (P.m lam)) +
        64 * (2 : ℝ)⁻¹ ^ ((P.t lam / 8 + 1) * (P.t lam / 8) / 2) +
        2 * √(((A.T lam + 4 : ℕ) : ℝ) * √(2 * (2 : ℝ)⁻¹ ^ (P.t lam / 8))))) : ℝ) :=
    Real.le_coe_toNNReal _
  change _ ≤
    (((A.T lam + 2 : ℕ) : ℝ≥0) *
      Real.toNNReal (eufCmaWinProb Sig (fullSabotageForger A) lam) : ℝ) +
    (((4 : ℕ) : ℝ≥0) *
      NNReal.sqrt (((A.T lam * (A.T lam + 2) : ℕ) : ℝ≥0) *
        Real.toNNReal (eufCmaWinProb Sig (fullSabotageForger A) lam)) : ℝ) +
    (((A.m_notes lam * A.m_notes lam : ℕ) : ℝ≥0) *
      cpaAdvantage Enc (fullCollisionCPAAdv P Enc) lam : ℝ) +
    (((2 * P.m lam * A.m_notes lam : ℕ) : ℝ≥0) *
      cpaAdvantage Enc (fullSabotageCPAAdv A) lam : ℝ) +
    (Real.toNNReal ((A.m_notes lam : ℝ) *
      (2 * ((P.N lam - P.C lam : ℕ) : ℝ) *
        ((125 / 144 : ℝ) ^ (P.t lam / 4) +
          (((P.t lam + 3) / 4 : ℕ) : ℝ) *
            (2 : ℝ) ^ (P.C lam * P.t lam + (P.t lam + 3) / 4) / (2 : ℝ) ^ (P.m lam)) +
      64 * (2 : ℝ)⁻¹ ^ ((P.t lam / 8 + 1) * (P.t lam / 8) / 2) +
      2 * √(((A.T lam + 4 : ℕ) : ℝ) * √(2 * (2 : ℝ)⁻¹ ^ (P.t lam / 8))))) : ℝ)
  have hterm_cpa : ((2 * P.m lam * A.m_notes lam : ℕ) : ℝ) *
      (cpaAdvantage Enc (fullSabotageCPAAdv A) lam : ℝ) =
      (((2 * P.m lam * A.m_notes lam : ℕ) : ℝ≥0) *
        cpaAdvantage Enc (fullSabotageCPAAdv A) lam : ℝ) := by push_cast; ring
  exact add_le_add
    (add_le_add
      (add_le_add (add_le_add hterm_sig1 hterm_sig2) (le_of_eq hterm_coll))
      (le_of_eq hterm_cpa))
    hterm_dist

end Papers.arxiv_2110_09733
