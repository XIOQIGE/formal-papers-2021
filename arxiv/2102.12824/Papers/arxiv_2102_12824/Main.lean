module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sangsoo Park, Sung Gwan Park, Bastien
   Cazaux, Kunsoo Park, Eric Rivals, "A Linear Time Algorithm for Constructing Hierarchical
   Overlap Graphs", arXiv:2102.12824v1, https://arxiv.org/abs/2102.12824v1. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.WordRAM.Footprint
public import CslibFrontier.Computability.WordRAM.ListOutput
public import Papers.arxiv_2102_12824.Algorithm
public import Papers.arxiv_2102_12824.Defs
public import Papers.arxiv_2102_12824.WordRAM.Code
public import Papers.arxiv_2102_12824.WordRAM.Codec
public import Papers.arxiv_2102_12824.WordRAM.Model

import Papers.arxiv_2102_12824.WordRAM.Mem
import Papers.arxiv_2102_12824.WordRAM.Proof1
import Papers.arxiv_2102_12824.WordRAM.Proof2
import Papers.arxiv_2102_12824.WordRAM.Proof3

/-!
# End-to-End Linear-Time & Linear-Space Word-RAM Construction of `HOG(P)` (Theorem 2)

Composes Phases 1–6 (`exec_hogSetupAndClear`, `exec_hogBuildTrie`, `exec_hogBfsBuild`,
`exec_hogComputeRCard`, `exec_hogComputeUp`, `exec_hogMark`, `exec_hogContractAndEmit`) into the
complete end-to-end Word-RAM execution theorem (`buildHOGCode_exec`,
`buildHOGProgram_computesListInTime`, `buildHOGProgram_executesList`), **Theorem 2**
(`theorem_buildHOG_linear_time_space`, `main.tex:298-300`), and a concrete Word-RAM witness on the
Figure 2 example (`fig2_wordram_witness`).

## Main results

* `Papers.«arxiv-2102.12824».buildHOGCode_exec`: structured execution certificate with time and
  memory-modification bounds for arbitrary valid `HOGInput`.
* `Papers.«arxiv-2102.12824».buildHOGProgram_computesListInTime`: `ComputesListInTime` certificate.
* `Papers.«arxiv-2102.12824».buildHOGProgram_executesList`: flat halting run with exact decoding
  `decodeHOG inp.patterns out = hog inp.patterns` and read/write footprints.
* `Papers.«arxiv-2102.12824».theorem_buildHOG_linear_time_space`: **Theorem 2**
  (`main.tex:298-300`): for any fixed constant alphabet size `σ`, `buildHOGProgram` builds
  `HOG(P)` in `O(‖P‖)` time and `O(‖P‖)` space.
* `Papers.«arxiv-2102.12824».fig2_wordram_witness`: concrete joint non-vacuity witness on Figure 2.
-/

public section

namespace Papers.arxiv_2102_12824

open Cslib.WordRAM
open Cslib.Algorithms.WordRAM.AhoCorasick
open HOGReg

/-- End-to-end structured execution certificate for `buildHOGCode` on any valid `HOGInput` and
fitting machine word width `w`: computes `encodeHOG inp` in `≤ buildHOGTime inp - 1` instructions
and modifies only memory addresses `< inp.spaceBound`. -/
theorem buildHOGCode_exec (inp : HOGInput) (w : ℕ) (hv : inp.Valid)
    (hw : Fits w inp.wordBound) :
    ∃ y, ExecWithin w buildHOGCode (.init inp.encode) y (buildHOGTime inp - 1) ∧
      outputList y.mem (y.regs out) = encodeHOG inp ∧
      Fits w (y.regs out + (encodeHOG inp).length) ∧
      Modifies (Finset.range inp.spaceBound) (Data.init inp.encode : Data 36).mem y.mem := by
  obtain ⟨y₁, he₁, hL₁, hM₁⟩ := exec_hogSetupAndClear inp w hw
  obtain ⟨y₂, he₂, hL₂, hM₂, hns₂⟩ := exec_hogBuildTrie inp w hv hw y₁ hL₁ hM₁
  obtain ⟨y₃, he₃, hL₃, hM₃, hns₃⟩ := exec_hogBfsBuild inp w hv hw y₂ hL₂ hM₂ hns₂
  obtain ⟨y₄, he₄, hL₄, rCard, hrc, hM₄, hns₄⟩ := exec_hogComputeRCard inp w hv hw y₃ hL₃ hM₃ hns₃
  obtain ⟨y₅, he₅, hL₅, hns₅, up, hup, hM₅⟩ := exec_hogComputeUp inp w hv hw y₄ hL₄ hM₄ hns₄
  obtain ⟨y₆, he₆, hL₆, hns₆, marked, hmk, hM₆⟩ :=
    exec_hogMark inp w hv hw hrc hup y₅ hL₅ hM₅ hns₅
  obtain ⟨y₇, he₇, _, hout₇, hfit₇, hhi₇⟩ :=
    exec_hogContractAndEmit inp w hv hw hmk y₆ hL₆ hM₆ hns₆
  have he_all : ExecWithin w buildHOGCode (.init inp.encode) y₇ (buildHOGTime inp - 1) :=
    (he₁.seq (he₂.seq (he₃.seq (he₄.seq (he₅.seq (he₆.seq he₇)))))).mono
      (buildHOGTime_ge_phases inp)
  have hmod : Modifies (Finset.range inp.spaceBound) (Data.init inp.encode : Data 36).mem y₇.mem :=
    by
    intro a ha
    have hge : inp.spaceBound ≤ a := by
      simp only [Finset.mem_range, not_lt] at ha; exact ha
    have hsb := inp.spaceBound_eq_totalLen
    have hlen := inp.length_encode
    have hinit0 : (Data.init inp.encode : Data 36).mem a = 0 := by
      rcases a with _ | k
      · omega
      · rw [Data.init_mem_succ, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        rfl
    rw [hhi₇ a hge, hinit0]
  exact ⟨y₇, he_all, hout₇, hfit₇, hmod⟩

/-- `buildHOGProgram` computes `encodeHOG` in `buildHOGTime` instructions on every valid `HOGInput`
and fitting machine word width `w`. -/
theorem buildHOGProgram_computesListInTime :
    buildHOGProgram.ComputesListInTime (fun _ inp => inp.encode)
      (fun inp _ => buildHOGTime inp)
      (fun inp w => inp.Valid ∧ Fits w inp.wordBound) encodeHOG := by
  have h := buildHOGCode.computesListInTime_program out
    (encode := fun _ (inp : HOGInput) => inp.encode)
    (time := fun inp _ => buildHOGTime inp - 1)
    (allowed := fun inp w => inp.Valid ∧ Fits w inp.wordBound)
    (f := encodeHOG)
    fun inp w ⟨hv, hw⟩ _ => by
      obtain ⟨y, he, hout, hfit, _⟩ := buildHOGCode_exec inp w hv hw
      exact ⟨y, he, hout, hfit⟩
  exact h.mono (fun inp _ => by have := buildHOGTime_pos inp; omega) (fun _ _ ha => ha)

/-- Flat Word-RAM execution certificate for `buildHOGProgram`: halts within `buildHOGTime inp`
instructions, outputs an encoding that losslessly decodes to exact `hog inp.patterns`, has finite
read/write footprints `R`, `W` bounded by the step count (with `Modifies W` and replay outside `R`),
and modifies only cells `< inp.spaceBound`. -/
theorem buildHOGProgram_executesList (inp : HOGInput) (w : ℕ) (hv : inp.Valid)
    (hw : Fits w inp.wordBound) :
    ∃ (t : State 36) (m v : ℕ) (R W : Finset ℕ),
      Runs w buildHOGProgram (.init inp.encode) t m ∧
      step w buildHOGProgram t = .halt v ∧
      m + 1 ≤ buildHOGTime inp ∧
      outputList t.data.mem v = encodeHOG inp ∧
      decodeHOG inp.patterns (outputList t.data.mem v) = hog inp.patterns ∧
      Fits w (v + (outputList t.data.mem v).length) ∧
      R.card ≤ m ∧ W.card ≤ m ∧
      Modifies W (Data.init inp.encode : Data 36).mem t.data.mem ∧
      (∀ (D : Finset ℕ) (s' : State 36), Disjoint R D →
        (State.init inp.encode : State 36).pc = s'.pc →
        (State.init inp.encode : State 36).data.AgreeOutside D s'.data →
        ∃ t', Runs w buildHOGProgram s' t' m ∧ t.pc = t'.pc ∧ t.data.AgreeOutside D t'.data) ∧
      Modifies (Finset.range inp.spaceBound) (Data.init inp.encode : Data 36).mem t.data.mem := by
  obtain ⟨y, ⟨m, hm, he⟩, hout, hfit, hmod⟩ := buildHOGCode_exec inp w hv hw
  have hruns : Runs w buildHOGProgram (.init inp.encode) ⟨buildHOGCode.size, y⟩ m :=
    buildHOGProgram_runs_of_exec he
  have hhalt : step w buildHOGProgram ⟨buildHOGCode.size, y⟩ = .halt (y.regs out) :=
    buildHOGProgram_step_halt
  obtain ⟨R, W, hR, hW, hmodW, hreplay⟩ := hruns.exists_footprints
  refine ⟨⟨buildHOGCode.size, y⟩, m, y.regs out, R, W, hruns, hhalt, ?_, hout, ?_, ?_, hR, hW,
    hmodW, hreplay, hmod⟩
  · have := buildHOGTime_pos inp; omega
  · rw [hout]; exact decodeHOG_encodeHOG inp hv
  · rwa [hout]

private theorem length_le_totalLen_of_nonempty {P : List (List ℕ)} (h : ∀ p ∈ P, p ≠ []) :
    P.length ≤ totalLen P := by
  induction P with
  | nil => simp only [List.length_nil, totalLen_nil, le_refl]
  | cons p ps ih =>
    have hp : 1 ≤ p.length := List.length_pos_of_ne_nil (h p List.mem_cons_self)
    have hps := ih fun q hq => h q (List.mem_cons_of_mem p hq)
    simp only [List.length_cons, totalLen_cons]
    omega

/-- **Theorem 2** (`main.tex:298-300`): *Given a set `P` of strings, `HOG(P)` can be built in
`O(‖P‖)` time and space.*

For any fixed constant alphabet size `σ`, there exist explicit constants `C_time` and `C_space`
depending only on `σ` such that for every nonempty collection `P` of nonempty strings over
`[0, σ)` and every machine word width `w` fitting the input workspace (`Fits w inp.wordBound`),
the fixed Word-RAM program `buildHOGProgram`:
1. halts in at most `C_time * totalLen P` instructions;
2. has read/write memory footprints `R.card ≤ C_time * totalLen P`, `W.card ≤ C_time * totalLen P`
   (with `Modifies W` and replay outside `R`), and modifies only addresses `< C_space * totalLen P`;
3. emits an output list of length `≤ 9 * totalLen P` whose lossless decoding `decodeHOG P out` is
   equal to the exact mathematical hierarchical overlap graph `hog P` (`Definition 1`). -/
theorem theorem_buildHOG_linear_time_space (σ : ℕ) :
    ∃ C_time C_space : ℕ,
      ∀ (P : List (List ℕ)), P ≠ [] → (∀ p ∈ P, p ≠ []) →
        let inp : HOGInput := { alphabetSize := σ, patterns := P }
        inp.Valid → ∀ w, Fits w inp.wordBound →
          ∃ (t : State 36) (m v : ℕ) (R W : Finset ℕ),
            Runs w buildHOGProgram (.init inp.encode) t m ∧
            step w buildHOGProgram t = .halt v ∧
            m + 1 ≤ C_time * totalLen P ∧
            R.card ≤ C_time * totalLen P ∧
            W.card ≤ C_time * totalLen P ∧
            Modifies W (Data.init inp.encode : Data 36).mem t.data.mem ∧
            (∀ (D : Finset ℕ) (s' : State 36), Disjoint R D →
              (State.init inp.encode : State 36).pc = s'.pc →
              (State.init inp.encode : State 36).data.AgreeOutside D s'.data →
              ∃ t', Runs w buildHOGProgram s' t' m ∧ t.pc = t'.pc ∧
                t.data.AgreeOutside D t'.data) ∧
            Modifies (Finset.range (C_space * totalLen P))
              (Data.init inp.encode : Data 36).mem t.data.mem ∧
            (outputList t.data.mem v).length ≤ 9 * totalLen P ∧
            decodeHOG P (outputList t.data.mem v) = hog P := by
  refine ⟨160 * σ + 1060, 4 * σ + 46, fun P hPne hne hv w hw => ?_⟩
  set inp : HOGInput := { alphabetSize := σ, patterns := P }
  have hlen_le : P.length ≤ totalLen P := length_le_totalLen_of_nonempty hne
  have htot_pos : 1 ≤ totalLen P := by
    have : 1 ≤ P.length := List.length_pos_of_ne_nil hPne
    omega
  obtain ⟨t, m, v, R, W, hruns, hhalt, hm, hout, hdec, _, hR, hW, hmodW, hreplay, hmod⟩ :=
    buildHOGProgram_executesList inp w hv hw
  have htime_le : buildHOGTime inp ≤ (160 * σ + 1060) * totalLen P :=
    buildHOGTime_le_linear inp hlen_le htot_pos
  have hspace_le : inp.spaceBound ≤ (4 * σ + 46) * totalLen P :=
    inp.spaceBound_le_linear hlen_le htot_pos
  have hout_le : (outputList t.data.mem v).length ≤ 9 * totalLen P := by
    rw [hout]
    have h1 := length_encodeHOG_le inp hv
    have hms : inp.maxS ≤ 2 * totalLen P := inp.maxS_le_two_mul_totalLen htot_pos
    omega
  have hmod' : Modifies (Finset.range ((4 * σ + 46) * totalLen P))
      (Data.init inp.encode : Data 36).mem t.data.mem :=
    fun a ha => hmod a (fun hlt => ha (Finset.mem_range.mpr
      (lt_of_lt_of_le (Finset.mem_range.mp hlt) hspace_le)))
  exact ⟨t, m, v, R, W, hruns, hhalt, hm.trans htime_le,
    hR.trans (by omega), hW.trans (by omega), hmodW, hreplay, hmod', hout_le, hdec⟩

/-- Joint non-vacuity witness for **Theorem 2** on the Figure 2 string set
`P = {caccgc, ccgcg, ccgca, cgct, gcc}` (`main.tex:284`) over alphabet size `σ = 4` and machine
word width `w = 16` (`inp.wordBound = 773 < 2^16`). -/
theorem fig2_wordram_witness :
    let inp : HOGInput := { alphabetSize := 4, patterns := fig2Patterns }
    inp.Valid ∧ Fits 16 inp.wordBound ∧
    ∃ (t : State 36) (m v : ℕ) (R W : Finset ℕ),
      Runs 16 buildHOGProgram (.init inp.encode) t m ∧
      step 16 buildHOGProgram t = .halt v ∧
      m + 1 ≤ buildHOGTime inp ∧
      R.card ≤ m ∧ W.card ≤ m ∧
      Modifies W (Data.init inp.encode : Data 36).mem t.data.mem ∧
      Modifies (Finset.range inp.spaceBound) (Data.init inp.encode : Data 36).mem t.data.mem ∧
      decodeHOG fig2Patterns (outputList t.data.mem v) = hog fig2Patterns := by
  have hv : ({ alphabetSize := 4, patterns := fig2Patterns } : HOGInput).Valid := by decide
  have hw : Fits 16 ({ alphabetSize := 4, patterns := fig2Patterns } : HOGInput).wordBound := by
    have hsb := ({ alphabetSize := 4, patterns := fig2Patterns } : HOGInput).spaceBound_eq_totalLen
    have htot : totalLen fig2Patterns = 23 := by decide
    have hlen : fig2Patterns.length = 5 := by decide
    dsimp only at hsb
    exact HOGInput.fits_wordBound_of_lt (by dsimp only; omega)
  obtain ⟨t, m, v, R, W, hruns, hhalt, hm, _, hdec, _, hR, hW, hmodW, _, hmod⟩ :=
    buildHOGProgram_executesList { alphabetSize := 4, patterns := fig2Patterns } 16 hv hw
  exact ⟨hv, hw, t, m, v, R, W, hruns, hhalt, hm, hR, hW, hmodW, hmod, hdec⟩

end Papers.arxiv_2102_12824
