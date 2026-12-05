module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Barmpalias, Lu Liu, "Irreducibility
   of enumerable betting strategies", arXiv:2112.14416, https://arxiv.org/abs/2112.14416.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14416.WinCertExtract
public import PaperLib.Computability.AlgorithmicRandomness.UniversalTest

import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import TauCeti.Computability.RE

/-!
# Effective Martin-Löf Test Construction from Finite Winning Certificates

Constructs a non-Martin-Löf-random sequence `X : ℕ → Bool` on which no limit of a monotone
computable rational family of bounded-root supermartingales succeeds, driven by computable finite
rational open-box winning certificates (`WinCert`): explicit dyadic rational schedules (`certCBox`,
`certDThresh`, `certCTarget`, `certEps`), uniform `Nat.rfindOpt` extraction
(`exists_computable_cert_of_rePred`), and prefix-monotone winning-tree simulation
(`exists_nonRandom_not_succeedsOn_of_stageRat`).

## Main declarations

- `Papers.arxiv_2112_14416.certCBox`, `Papers.arxiv_2112_14416.certDThresh`,
  `Papers.arxiv_2112_14416.certCTarget`, `Papers.arxiv_2112_14416.certEps`.
- `Papers.arxiv_2112_14416.exists_computable_cert_of_rePred`,
  `Papers.arxiv_2112_14416.exists_nonRandom_not_succeedsOn_of_stageRat`.

## Source correspondence

- `generalizebetting3combine.tex` (Claim `\label{singeqgen1}`, lines 71–131):
  `exists_computable_cert_of_rePred`.
- `singlesidedcombine.tex` (Proof of Theorem `\label{singth3}`, lines 156–249):
  `exists_nonRandom_not_succeedsOn_of_stageRat`.
-/

public section

namespace Papers.arxiv_2112_14416

open Computability
open scoped ENNReal

/-! ### 1. Computable Schedules and `WinCert` Witness Extraction -/

/-- Rational open-box root capital threshold at stage `r`: `2 - 3 * 2⁻¹ ^ (r + 2)`. -/
def certCBox (r : ℕ) : ℚ := 2 - 3 * (2 : ℚ)⁻¹ ^ (r + 2)

/-- Definitional unfolding of `certCBox`. -/
theorem certCBox_def (r : ℕ) : certCBox r = 2 - 3 * (2 : ℚ)⁻¹ ^ (r + 2) := by rfl

/-- Rational catching threshold at stage `r`: `2 - 2 * 2⁻¹ ^ (r + 2)`. -/
def certDThresh (r : ℕ) : ℚ := 2 - 2 * (2 : ℚ)⁻¹ ^ (r + 2)

/-- Definitional unfolding of `certDThresh`. -/
theorem certDThresh_def (r : ℕ) : certDThresh r = 2 - 2 * (2 : ℚ)⁻¹ ^ (r + 2) := by rfl

/-- Normalized target root threshold `< 1` at stage `r`:
`(certCBox r / certDThresh r + 1) / 2`. -/
def certCTarget (r : ℕ) : ℚ := (certCBox r / certDThresh r + 1) / 2

/-- Definitional unfolding of `certCTarget`. -/
theorem certCTarget_def (r : ℕ) :
    certCTarget r = (certCBox r / certDThresh r + 1) / 2 := by rfl

/-- Rational measure-cost budget at stage `r`: `2⁻¹ ^ (r + 2)`. -/
def certEps (r : ℕ) : ℚ := (2 : ℚ)⁻¹ ^ (r + 2)

/-- Definitional unfolding of `certEps`. -/
theorem certEps_def (r : ℕ) : certEps r = (2 : ℚ)⁻¹ ^ (r + 2) := by rfl

private lemma two_inv_pow_add_two_pos (r : ℕ) : (0 : ℚ) < (2 : ℚ)⁻¹ ^ (r + 2) := by positivity

private lemma two_inv_pow_add_two_le_quarter (r : ℕ) : (2 : ℚ)⁻¹ ^ (r + 2) ≤ 1 / 4 :=
  calc (2 : ℚ)⁻¹ ^ (r + 2) ≤ (2 : ℚ)⁻¹ ^ 2 :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    _ = 1 / 4 := by norm_num

/-- Positivity of `certEps r`. -/
theorem certEps_pos (r : ℕ) : 0 < certEps r := two_inv_pow_add_two_pos r

/-- Positivity of `certCBox r`. -/
theorem certCBox_pos (r : ℕ) : 0 < certCBox r := by
  rw [certCBox_def]; linarith [two_inv_pow_add_two_le_quarter r]

/-- Positivity of `certDThresh r`. -/
theorem certDThresh_pos (r : ℕ) : 0 < certDThresh r := by
  rw [certDThresh_def]; linarith [two_inv_pow_add_two_le_quarter r]

/-- Upper bound `certDThresh r < 2`. -/
theorem certDThresh_lt_two (r : ℕ) : certDThresh r < 2 := by
  rw [certDThresh_def]; linarith [two_inv_pow_add_two_pos r]

/-- Strict ordering `certCBox r < certDThresh r`. -/
theorem certCBox_lt_certDThresh (r : ℕ) : certCBox r < certDThresh r := by
  rw [certCBox_def, certDThresh_def]; linarith [two_inv_pow_add_two_pos r]

/-- Normalized target bound `certCTarget r < 1`. -/
theorem certCTarget_lt_one (r : ℕ) : certCTarget r < 1 := by
  rw [certCTarget_def]
  linarith [(div_lt_one (certDThresh_pos r)).mpr (certCBox_lt_certDThresh r)]

/-- Box-margin gap `certCBox r < certCTarget r * certDThresh r`. -/
theorem certCBox_lt_certCTarget_mul_certDThresh (r : ℕ) :
    certCBox r < certCTarget r * certDThresh r := by
  rw [certCTarget_def]
  have hd : 0 < certDThresh r := certDThresh_pos r
  have hdiv : certCBox r / certDThresh r < (certCBox r / certDThresh r + 1) / 2 := by
    linarith [(div_lt_one hd).mpr (certCBox_lt_certDThresh r)]
  calc certCBox r = (certCBox r / certDThresh r) * certDThresh r := (div_mul_cancel₀ _ hd.ne').symm
    _ < ((certCBox r / certDThresh r + 1) / 2) * certDThresh r := mul_lt_mul_of_pos_right hdiv hd

/-- Exact dyadic gap identity `certCBox (r + 1) - certDThresh r = 2⁻¹ ^ (r + 3)`. -/
theorem certCBox_succ_sub_certDThresh (r : ℕ) :
    certCBox (r + 1) - certDThresh r = (2 : ℚ)⁻¹ ^ (r + 3) := by
  rw [certCBox_def, certDThresh_def]
  have hpow : (2 : ℚ)⁻¹ ^ (r + 2) = 2 * (2 : ℚ)⁻¹ ^ (r + 3) := by
    rw [show r + 3 = (r + 2) + 1 by omega, pow_succ]; ring
  rw [hpow]; ring

/-- Strict monotonicity across stages: `certDThresh r < certCBox (r + 1)`. -/
theorem certDThresh_lt_certCBox_succ (r : ℕ) : certDThresh r < certCBox (r + 1) := by
  have := certCBox_succ_sub_certDThresh r
  linarith [show (0 : ℚ) < (2 : ℚ)⁻¹ ^ (r + 3) by positivity]

/-- Computability of `certEps`. -/
theorem computable_certEps : Computable certEps :=
  (computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹)
    (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 2))).of_eq fun r ↦
    (certEps_def r).symm

/-- Computability of `certCBox`. -/
theorem computable_certCBox : Computable certCBox :=
  (computable_rat_sub.comp (Computable.const (2 : ℚ))
    (computable_rat_mul.comp (Computable.const (3 : ℚ)) computable_certEps)).of_eq fun r ↦ by
    simp [certCBox_def, certEps_def]

/-- Computability of `certDThresh`. -/
theorem computable_certDThresh : Computable certDThresh :=
  (computable_rat_sub.comp (Computable.const (2 : ℚ))
    (computable_rat_mul.comp (Computable.const (2 : ℚ)) computable_certEps)).of_eq fun r ↦ by
    simp [certDThresh_def, certEps_def]

/-- Computability of `certCTarget`. -/
theorem computable_certCTarget : Computable certCTarget :=
  (computable_rat_div.comp
    (computable_rat_add.comp (computable_rat_div.comp computable_certCBox computable_certDThresh)
      (Computable.const (1 : ℚ)))
    (Computable.const (2 : ℚ))).of_eq fun r ↦ (certCTarget_def r).symm

section ComputabilityHelpers

open Computable (fst snd pair list_getElem?)

/-- Uniform computable extraction of `(nOf, certOf)` via bounded `evaln` minimization (`rfindOpt`)
from an `REPred` validation predicate `R` and stagewise existential certificate guarantees. -/
theorem exists_computable_cert_of_rePred
    {R : ℕ × ℕ × ℕ × RatBox (ℕ × List Bool) → Prop} (hR : REPred R)
    {kOf lvlOf : ℕ → ℕ} (hk : Computable kOf) (hlvl : Computable lvlOf)
    (hex : ∀ r : ℕ, ∃ n cert, 1 ≤ n ∧
      ValidWinCert R (lvlOf r) (kOf r) (certCBox r) (certDThresh r) n (certEps r) cert) :
    ∃ (nOf : ℕ → ℕ) (certOf : ℕ → WinCert), Computable nOf ∧ Computable certOf ∧
      ∀ r : ℕ, 1 ≤ nOf r ∧
        ValidWinCert R (lvlOf r) (kOf r) (certCBox r) (certDThresh r) (nOf r) (certEps r)
          (certOf r) := by
  let P : ℕ × ℕ × WinCert → Prop := fun p ↦ 1 ≤ p.2.1 ∧
    ValidWinCert R (lvlOf p.1) (kOf p.1) (certCBox p.1) (certDThresh p.1) p.2.1 (certEps p.1) p.2.2
  have hP1 : REPred fun p : ℕ × ℕ × WinCert ↦ 1 ≤ p.2.1 :=
    (Primrec.nat_le.decide.to_comp.comp (Computable.const 1) (fst.comp snd)).computablePred.to_re
  have hP2 : REPred fun p : ℕ × ℕ × WinCert ↦ ValidWinCert R (lvlOf p.1) (kOf p.1)
      (certCBox p.1) (certDThresh p.1) p.2.1 (certEps p.1) p.2.2 :=
    Partrec.comp (rePred_validWinCert hR)
      (((hlvl.comp fst).pair ((hk.comp fst).pair ((computable_certCBox.comp fst).pair
        ((computable_certDThresh.comp fst).pair ((fst.comp snd).pair
          (computable_certEps.comp fst)))))).pair (snd.comp snd))
  obtain ⟨c, hc⟩ :=
    Nat.Partrec.Code.exists_code.mp (Partrec.bind_decode₂_iff.mp (rePred_and hP1 hP2))
  have hdom_iff : ∀ p : ℕ × ℕ × WinCert,
      P p ↔ ∃ steps : ℕ, (c.evaln steps (Encodable.encode p)).isSome = true := by
    intro p
    have hd : (c.eval (Encodable.encode p)).Dom ↔ P p := by
      have hq := congr_arg Part.Dom (congr_fun hc (Encodable.encode p))
      rw [Encodable.decode₂_encode p] at hq; simpa [Part.assert] using hq
    rw [← hd, Part.dom_iff_mem]
    simp only [Nat.Partrec.Code.evaln_complete, Option.mem_def, Option.isSome_iff_exists]
    exact ⟨fun ⟨x, s, hk⟩ ↦ ⟨s, x, hk⟩, fun ⟨s, x, hk⟩ ↦ ⟨x, s, hk⟩⟩
  let probe (r u : ℕ) : Option (ℕ × WinCert) :=
    (Encodable.decode u.unpair.2.unpair.2 : Option WinCert).bind fun cert ↦
      bif (c.evaln u.unpair.1 (Encodable.encode (r, u.unpair.2.unpair.1, cert))).isSome
      then some (u.unpair.2.unpair.1, cert) else none
  have hprobe : Computable₂ probe := by
    have hsteps : Computable fun p : ℕ × ℕ ↦ p.2.unpair.1 :=
      Primrec.fst.to_comp.comp (Primrec.unpair.to_comp.comp snd)
    have hn' : Computable fun p : ℕ × ℕ ↦ p.2.unpair.2.unpair.1 :=
      Primrec.fst.to_comp.comp (Primrec.unpair.to_comp.comp
        (Primrec.snd.to_comp.comp (Primrec.unpair.to_comp.comp snd)))
    have hdec : Computable fun p : ℕ × ℕ ↦
        (Encodable.decode p.2.unpair.2.unpair.2 : Option WinCert) :=
      Primrec.decode.to_comp.comp (Primrec.snd.to_comp.comp (Primrec.unpair.to_comp.comp
        (Primrec.snd.to_comp.comp (Primrec.unpair.to_comp.comp snd))))
    have hev : Computable fun z : (ℕ × ℕ) × WinCert ↦ (c.evaln z.1.2.unpair.1
        (Encodable.encode (z.1.1, z.1.2.unpair.2.unpair.1, z.2))).isSome :=
      (Primrec.option_isSome.to_comp.comp (Nat.Partrec.Code.primrec_evaln.to_comp.comp
        (((hsteps.comp fst).pair (Computable.const c)).pair
          (Computable.encode.comp ((fst.comp fst).pair ((hn'.comp fst).pair snd)))))).of_eq
        fun _ ↦ rfl
    have hbranch : Computable fun z : (ℕ × ℕ) × WinCert ↦
        bif (c.evaln z.1.2.unpair.1
          (Encodable.encode (z.1.1, z.1.2.unpair.2.unpair.1, z.2))).isSome
        then some (z.1.2.unpair.2.unpair.1, z.2) else none :=
      (Computable.cond hev
        ((Primrec.option_some.to_comp.comp ((hn'.comp fst).pair snd)).of_eq fun _ ↦ rfl)
        (Computable.const (none : Option (ℕ × WinCert)))).of_eq fun _ ↦ rfl
    refine Computable₂.mk <| (Computable.option_casesOn hdec
      (Computable.const (none : Option (ℕ × WinCert))) hbranch.to₂).of_eq fun ⟨r, u⟩ ↦ ?_
    dsimp only [probe]; cases (Encodable.decode u.unpair.2.unpair.2 : Option WinCert) <;> rfl
  have hsearch_dom : ∀ r : ℕ, (Nat.rfindOpt (probe r)).Dom := by
    intro r; obtain ⟨n, cert, hn1, hvc⟩ := hex r
    obtain ⟨steps, hsteps⟩ := (hdom_iff (r, n, cert)).mp ⟨hn1, hvc⟩
    refine Nat.rfindOpt_dom.mpr
      ⟨Nat.pair steps (Nat.pair n (Encodable.encode cert)), (n, cert), ?_⟩
    simp only [probe, Nat.unpair_pair, Encodable.encodek, Option.bind_some, Option.mem_def, hsteps]
    rfl
  let pairOf (r : ℕ) : ℕ × WinCert := (Nat.rfindOpt (probe r)).get (hsearch_dom r)
  have hpair_comp : Computable pairOf :=
    (Partrec.rfindOpt hprobe).of_eq_tot fun r ↦ Part.get_mem (hsearch_dom r)
  refine ⟨fun r ↦ (pairOf r).1, fun r ↦ (pairOf r).2, fst.comp hpair_comp, snd.comp hpair_comp,
    fun r ↦ ?_⟩
  obtain ⟨u, hu⟩ := Nat.rfindOpt_spec (Part.get_mem (hsearch_dom r))
  have hu' : probe r u = some (pairOf r) := hu
  dsimp only [probe] at hu'
  cases hdec : (Encodable.decode u.unpair.2.unpair.2 : Option WinCert) with
  | none => rw [hdec] at hu'; simp at hu'
  | some cert =>
    rw [hdec, Option.bind_some] at hu'
    cases hsome : (c.evaln u.unpair.1 (Encodable.encode (r, u.unpair.2.unpair.1, cert))).isSome
      with
    | false => rw [hsome] at hu'; simp at hu'
    | true =>
      rw [hsome] at hu'
      have hp : pairOf r = (u.unpair.2.unpair.1, cert) := (Option.some.inj hu').symm
      simpa [hp] using (hdom_iff (r, u.unpair.2.unpair.1, cert)).mpr ⟨u.unpair.1, hsome⟩

/-! ### 2. Finite Winning-Tree Runner and Martin-Löf Test Construction -/

private def cumLen (nOf : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => cumLen nOf r + nOf r

private lemma computable_cumLen {nOf : ℕ → ℕ} (hnOf : Computable nOf) :
    Computable (cumLen nOf) := by
  have hrec : Computable fun r : ℕ ↦
      Nat.rec (motive := fun _ ↦ ℕ) 0 (fun k acc ↦ acc + nOf k) r :=
    Computable.nat_rec Computable.id (Computable.const 0)
      (Primrec.nat_add.to_comp.comp (snd.comp snd) (hnOf.comp (fst.comp snd))).to₂
  refine hrec.of_eq fun r ↦ ?_
  induction r with | zero => rfl | succ r ih => simp [cumLen, ih]

private lemma cumLen_le_of_le {nOf : ℕ → ℕ} {i j : ℕ} (hij : i ≤ j) :
    cumLen nOf i ≤ cumLen nOf j := by
  induction hij with | refl => exact le_rfl | @step m _ ih => exact ih.trans (Nat.le_add_right _ _)

private lemma le_cumLen_of_pos {nOf : ℕ → ℕ} (hpos : ∀ r, 1 ≤ nOf r) (r : ℕ) :
    r ≤ cumLen nOf r := by
  induction r with | zero => exact le_rfl | succ r ih => simp only [cumLen]; have := hpos r; omega

private lemma exists_cumLen_interval {nOf : ℕ → ℕ} (hpos : ∀ r, 1 ≤ nOf r) (L : ℕ) :
    ∃ r : ℕ, cumLen nOf r ≤ L ∧ L ≤ cumLen nOf (r + 1) := by
  induction L with
  | zero => exact ⟨0, le_rfl, Nat.zero_le _⟩
  | succ L ih =>
    obtain ⟨r, hlo, hhi⟩ := ih
    rcases lt_or_eq_of_le hhi with hlt | heq
    · exact ⟨r, hlo.trans (Nat.le_succ L), hlt⟩
    · have := hpos (r + 1)
      exact ⟨r + 1, by omega, by change L + 1 ≤ cumLen nOf (r + 1) + nOf (r + 1); omega⟩

private def scaleRat (nOf : ℕ → ℕ) (j : ℕ) : ℚ := (2 : ℚ)⁻¹ ^ (cumLen nOf j + j + 4)

private lemma scaleRat_pos (nOf : ℕ → ℕ) (j : ℕ) : 0 < scaleRat nOf j := by
  dsimp only [scaleRat]; positivity

private lemma computable_scaleRat {nOf : ℕ → ℕ} (hnOf : Computable nOf) :
    Computable (scaleRat nOf) :=
  (computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹)
    (Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp (computable_cumLen hnOf) Computable.id)
      (Computable.const 4))).of_eq fun _ ↦ rfl

private lemma computable_list_find? {σ β : Type*} [Primcodable σ] [Primcodable β]
    {f : σ → List β} {p : σ × β → Bool} (hf : Computable f) (hp : Computable p) :
    Computable fun s ↦ (f s).find? (fun b ↦ p (s, b)) := by
  have hstep : Computable fun q : σ × β × Option β ↦
      bif p (q.1, q.2.1) then some q.2.1 else q.2.2 :=
    (Computable.cond (hp.comp (fst.pair (fst.comp snd)))
      (Primrec.option_some.to_comp.comp (fst.comp snd)) (snd.comp snd)).of_eq fun _ ↦ rfl
  refine (computable_list_foldr hf (Computable.const (none : Option β)) hstep).of_eq fun s ↦ ?_
  induction f s with
  | nil => rfl
  | cons b bs ih => simp only [List.find?_cons, List.foldr_cons, ih]; cases p (s, b) <;> rfl

private lemma computable_rat_le_bool {σ : Type*} [Primcodable σ]
    {f g : σ → ℚ} (hf : Computable f) (hg : Computable g) :
    Computable fun s ↦ decide (f s ≤ g s) := by
  obtain ⟨fle, hfle, heq⟩ := ComputablePred.computable_iff.mp computablePred_rat_le
  refine (hfle.comp (hf.pair hg)).of_eq fun s ↦ ?_
  have hs := congr_fun heq (f s, g s); dsimp only at hs
  exact Bool.eq_iff_iff.mpr ((Eq.to_iff hs).symm.trans decide_eq_true_iff.symm)

private def sumUpTo (nOf : ℕ → ℕ) (g : ℕ → ℕ → List Bool → ℚ) (r t : ℕ) (σ : List Bool) : ℚ :=
  (List.range (r + 1)).foldl (fun acc j ↦ acc + scaleRat nOf j * g j t σ) 0

private lemma sumUpTo_eq_sum (nOf : ℕ → ℕ) (g : ℕ → ℕ → List Bool → ℚ) (r t : ℕ) (σ : List Bool) :
    sumUpTo nOf g r t σ = ∑ j : Fin (r + 1), scaleRat nOf j.1 * g j.1 t σ := by
  suffices ∀ k : ℕ, (List.range k).foldl (fun acc j ↦ acc + scaleRat nOf j * g j t σ) 0 =
      ∑ j : Fin k, scaleRat nOf j.1 * g j.1 t σ from this (r + 1)
  intro k; induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Fin.sum_univ_castSucc]
    simp

private lemma computable_sumUpTo {nOf : ℕ → ℕ} (hnOf : Computable nOf)
    {g : ℕ → ℕ → List Bool → ℚ}
    (hg : Computable fun p : (ℕ × ℕ) × List Bool ↦ g p.1.1 p.1.2 p.2) :
    Computable fun q : (ℕ × ℕ) × List Bool ↦ sumUpTo nOf g q.1.1 q.1.2 q.2 := by
  let S := (ℕ × ℕ) × List Bool
  have hrange : Computable fun q : S ↦ List.range (q.1.1 + 1) :=
    (Primrec.list_range.to_comp.comp (Primrec.succ.to_comp.comp (fst.comp fst))).of_eq fun _ ↦ rfl
  have hterm : Computable fun z : S × ℚ × ℕ ↦
      z.2.1 + scaleRat nOf z.2.2 * g z.2.2 z.1.1.2 z.1.2 :=
    (computable_rat_add.comp (fst.comp snd) (computable_rat_mul.comp
      ((computable_scaleRat hnOf).comp (snd.comp snd))
      (hg.comp (((snd.comp snd).pair (snd.comp (fst.comp fst))).pair (snd.comp fst))))).of_eq
      fun _ ↦ rfl
  exact (computable_list_foldl hrange (Computable.const (0 : ℚ)) hterm).of_eq fun _ ↦ rfl

private def catchBool (nOf : ℕ → ℕ) (g : ℕ → ℕ → List Bool → ℚ) (r : ℕ)
    (ρ_prev : List Bool) (t : ℕ) (σs : List (List Bool)) : Bool :=
  σs.all fun σ ↦ (List.range (σ.length + 1)).any fun l ↦
    decide (certDThresh r ≤ sumUpTo nOf g r t (ρ_prev ++ σ.take l))

private lemma catchBool_eq_true_iff (nOf : ℕ → ℕ) (g : ℕ → ℕ → List Bool → ℚ)
    (r : ℕ) (ρ_prev : List Bool) (t : ℕ) (σs : List (List Bool)) :
    catchBool nOf g r ρ_prev t σs = true ↔
      ∀ σ ∈ σs, ∃ τ : List Bool, τ <+: σ ∧ certDThresh r ≤ sumUpTo nOf g r t (ρ_prev ++ τ) := by
  simp only [catchBool, List.all_eq_true, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h σ hσ ↦ let ⟨l, _, hl⟩ := h σ hσ; ⟨σ.take l, List.take_prefix l σ, hl⟩,
    fun h σ hσ ↦ let ⟨τ, hp, hl⟩ := h σ hσ
      ⟨τ.length, Nat.lt_succ_of_le hp.length_le, (List.prefix_iff_eq_take.mp hp) ▸ hl⟩⟩

private lemma computable_catchBool {nOf : ℕ → ℕ} (hnOf : Computable nOf)
    {g : ℕ → ℕ → List Bool → ℚ}
    (hg : Computable fun p : (ℕ × ℕ) × List Bool ↦ g p.1.1 p.1.2 p.2) :
    Computable fun q : (ℕ × List Bool × ℕ) × List (List Bool) ↦
      catchBool nOf g q.1.1 q.1.2.1 q.1.2.2 q.2 := by
  let P := (ℕ × List Bool × ℕ) × List Bool
  have hword : Computable fun z : P × ℕ ↦ z.1.1.2.1 ++ z.1.2.take z.2 :=
    (Primrec.list_append.to_comp.comp (fst.comp (snd.comp (fst.comp fst)))
      (Primrec.list_take.to_comp.comp snd (snd.comp fst))).of_eq fun _ ↦ rfl
  have hsum : Computable fun z : P × ℕ ↦
      sumUpTo nOf g z.1.1.1 z.1.1.2.2 (z.1.1.2.1 ++ z.1.2.take z.2) :=
    ((computable_sumUpTo hnOf hg).comp
      (((fst.comp (fst.comp fst)).pair (snd.comp (snd.comp (fst.comp fst)))).pair
        hword)).of_eq fun _ ↦ rfl
  have hstep : Computable fun z : P × ℕ ↦ decide (certDThresh z.1.1.1 ≤
      sumUpTo nOf g z.1.1.1 z.1.1.2.2 (z.1.1.2.1 ++ z.1.2.take z.2)) :=
    (computable_rat_le_bool (computable_certDThresh.comp (fst.comp (fst.comp fst))) hsum).of_eq
      fun _ ↦ rfl
  have hrange : Computable fun p : P ↦ List.range (p.2.length + 1) :=
    (Primrec.list_range.to_comp.comp (Primrec.succ.to_comp.comp (Computable.list_length.comp snd)))
      |>.of_eq fun _ ↦ rfl
  have hone : Computable fun p : P ↦ (List.range (p.2.length + 1)).any fun l ↦
      decide (certDThresh p.1.1 ≤ sumUpTo nOf g p.1.1 p.1.2.2 (p.1.2.1 ++ p.2.take l)) :=
    (computable_list_any hrange hstep).of_eq fun _ ↦ rfl
  have hone' : Computable fun z : ((ℕ × List Bool × ℕ) × List (List Bool)) × List Bool ↦
      (List.range (z.2.length + 1)).any fun l ↦
        decide (certDThresh z.1.1.1 ≤ sumUpTo nOf g z.1.1.1 z.1.1.2.2 (z.1.1.2.1 ++ z.2.take l)) :=
    (hone.comp ((fst.comp fst).pair snd)).of_eq fun _ ↦ rfl
  exact (computable_list_all snd hone').of_eq fun _ ↦ rfl

private def evalFAtRat (nOf : ℕ → ℕ) (g : ℕ → ℕ → List Bool → ℚ)
    (r : ℕ) (ρ_prev : List Bool) (ts : List ℕ) (t : ℕ) (z : ℕ × ℕ × List Bool) : ℚ :=
  if z.2.1 < r + 1 then scaleRat nOf z.2.1 * g z.2.1 (ts[z.1]?.getD t) (ρ_prev ++ z.2.2) else 0

private def evalBoxAt (nOf : ℕ → ℕ) (g : ℕ → ℕ → List Bool → ℚ) (r : ℕ)
    (ρ_prev : List Bool) (ts : List ℕ) (t : ℕ) (B : RatBox (ℕ × ℕ × List Bool)) : Bool :=
  B.all fun b ↦ let v := evalFAtRat nOf g r ρ_prev ts t b.1
    (b.2.1.all fun l ↦ decide (l < v)) && (b.2.2.all fun u ↦ decide (v < u))

private lemma computable_evalBoxAt {nOf : ℕ → ℕ} (hnOf : Computable nOf)
    {g : ℕ → ℕ → List Bool → ℚ}
    (hg : Computable fun p : (ℕ × ℕ) × List Bool ↦ g p.1.1 p.1.2 p.2) :
    Computable fun q : (ℕ × List Bool × List ℕ × ℕ) × RatBox (ℕ × ℕ × List Bool) ↦
      evalBoxAt nOf g q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 := by
  let Q := (ℕ × List Bool × List ℕ × ℕ) × RatBox (ℕ × ℕ × List Bool)
  let Z := Q × RatBound (ℕ × ℕ × List Bool)
  have hr : Computable fun z : Z ↦ z.1.1.1 := fst.comp (fst.comp fst)
  have hρ : Computable fun z : Z ↦ z.1.1.2.1 := fst.comp (snd.comp (fst.comp fst))
  have hts : Computable fun z : Z ↦ z.1.1.2.2.1 := fst.comp (snd.comp (snd.comp (fst.comp fst)))
  have ht : Computable fun z : Z ↦ z.1.1.2.2.2 := snd.comp (snd.comp (snd.comp (fst.comp fst)))
  have hj : Computable fun z : Z ↦ z.2.1.2.1 := fst.comp (snd.comp (fst.comp snd))
  have hlt : Computable fun z : Z ↦ decide (z.2.1.2.1 < z.1.1.1 + 1) :=
    (Primrec.nat_lt.decide.to_comp.comp hj (Primrec.succ.to_comp.comp hr)).of_eq fun _ ↦ rfl
  have htime : Computable fun z : Z ↦ z.1.1.2.2.1[z.2.1.1]?.getD z.1.1.2.2.2 :=
    (Primrec.option_getD.to_comp.comp
      (list_getElem?.comp hts (fst.comp (fst.comp snd))) ht).of_eq fun _ ↦ rfl
  have hword : Computable fun z : Z ↦ z.1.1.2.1 ++ z.2.1.2.2 :=
    (Primrec.list_append.to_comp.comp hρ (snd.comp (snd.comp (fst.comp snd)))).of_eq fun _ ↦ rfl
  have hval : Computable fun z : Z ↦ scaleRat nOf z.2.1.2.1 *
      g z.2.1.2.1 (z.1.1.2.2.1[z.2.1.1]?.getD z.1.1.2.2.2) (z.1.1.2.1 ++ z.2.1.2.2) :=
    (computable_rat_mul.comp ((computable_scaleRat hnOf).comp hj)
      (hg.comp ((hj.pair htime).pair hword))).of_eq fun _ ↦ rfl
  have hv : Computable fun z : Z ↦
      evalFAtRat nOf g z.1.1.1 z.1.1.2.1 z.1.1.2.2.1 z.1.1.2.2.2 z.2.1 :=
    (Computable.cond hlt hval (Computable.const (0 : ℚ))).of_eq fun z ↦ by
      dsimp only [evalFAtRat]; cases h : decide (z.2.1.2.1 < z.1.1.1 + 1) <;> simp_all
  have hlo : Computable fun z : Z ↦ z.2.2.1.all fun l ↦
      decide (l < evalFAtRat nOf g z.1.1.1 z.1.1.2.1 z.1.1.2.2.1 z.1.1.2.2.2 z.2.1) :=
    (computable_option_all (fst.comp (snd.comp snd))
      (computable_rat_lt_bool snd (hv.comp fst))).of_eq fun _ ↦ rfl
  have hhi : Computable fun z : Z ↦ z.2.2.2.all fun u ↦
      decide (evalFAtRat nOf g z.1.1.1 z.1.1.2.1 z.1.1.2.2.1 z.1.1.2.2.2 z.2.1 < u) :=
    (computable_option_all (snd.comp (snd.comp snd))
      (computable_rat_lt_bool (hv.comp fst) snd)).of_eq fun _ ↦ rfl
  have hbd : Computable fun z : Z ↦ (z.2.2.1.all fun l ↦
        decide (l < evalFAtRat nOf g z.1.1.1 z.1.1.2.1 z.1.1.2.2.1 z.1.1.2.2.2 z.2.1)) &&
      (z.2.2.2.all fun u ↦
        decide (evalFAtRat nOf g z.1.1.1 z.1.1.2.1 z.1.1.2.2.1 z.1.1.2.2.2 z.2.1 < u)) :=
    (Primrec.and.to_comp.comp hlo hhi).of_eq fun _ ↦ rfl
  exact (computable_list_all snd hbd).of_eq fun _ ↦ rfl

private def initNode (cert : WinCert) : WinNode :=
  match cert[0]? with
  | none => ⟨[], [], [], []⟩
  | some root => match root.branches[0]? with
    | none => root
    | some br => (cert[br.2.2]?).getD root

private lemma computable_initNode : Computable initNode := by
  have hget0 : Computable fun cert : WinCert ↦ cert[0]? :=
    list_getElem?.comp (Computable.id (α := WinCert)) (Computable.const 0)
  have hbr0 : Computable fun p : WinCert × WinNode ↦ p.2.branches[0]? :=
    list_getElem?.comp (computable_winNodeBranches.comp snd) (Computable.const 0)
  have hchild : Computable fun q : (WinCert × WinNode) ×
      (RatBox (ℕ × ℕ × List Bool) × List Bool × ℕ) ↦ (q.1.1[q.2.2.2]?).getD q.1.2 :=
    (Primrec.option_getD.to_comp.comp
      (list_getElem?.comp (fst.comp fst) (snd.comp (snd.comp snd))) (snd.comp fst)).of_eq
      fun _ ↦ rfl
  have hsome : Computable fun p : WinCert × WinNode ↦
      Option.casesOn (motive := fun _ ↦ WinNode) p.2.branches[0]? p.2 fun br ↦
        (p.1[br.2.2]?).getD p.2 :=
    Computable.option_casesOn hbr0 snd hchild.to₂
  refine (Computable.option_casesOn hget0 (Computable.const (⟨[], [], [], []⟩ : WinNode))
    hsome.to₂).of_eq fun cert ↦ ?_
  dsimp only [initNode]; cases cert[0]? with
  | none => rfl | some root => dsimp only; cases root.branches[0]? <;> rfl

private def nextTimeMin (ts : List ℕ) : ℕ :=
  match ts.reverse[0]? with | none => 0 | some tl => tl + 1

private lemma nextTimeMin_eq (ts : List ℕ) : nextTimeMin ts = ts.getLast?.elim 0 (· + 1) := by
  cases ts using List.reverseRecOn with | nil => rfl | append_singleton _ _ => simp [nextTimeMin]

private lemma computable_nextTimeMin : Computable nextTimeMin :=
  (Computable.option_casesOn (list_getElem?.comp Primrec.list_reverse.to_comp (Computable.const 0))
    (Computable.const 0) (Primrec.succ.to_comp.comp (Computable.snd (α := List ℕ) (β := ℕ))).to₂)
    |>.of_eq fun ts ↦ by dsimp only [nextTimeMin]; cases ts.reverse[0]? <;> rfl

private def canStepAt (nOf : ℕ → ℕ) (g : ℕ → ℕ → List Bool → ℚ)
    (r : ℕ) (ρ_prev : List Bool) (ts : List ℕ) (u : WinNode) (t : ℕ) : Bool :=
  decide (nextTimeMin ts ≤ t) && catchBool nOf g r ρ_prev t u.strings &&
    u.branches.any (fun br ↦ evalBoxAt nOf g r ρ_prev ts t br.1)

private def stepTrace (nOf : ℕ → ℕ) (g : ℕ → ℕ → List Bool → ℚ)
    (cert : WinCert) (r : ℕ) (ρ_prev : List Bool) (s : ℕ)
    (st : WinNode × List ℕ) : Option (WinNode × List ℕ) :=
  ((List.range (s + 1)).find? (canStepAt nOf g r ρ_prev st.2 st.1)).bind fun t ↦
    (st.1.branches.find? (fun br ↦ evalBoxAt nOf g r ρ_prev st.2 t br.1)).map fun br ↦
      ((cert[br.2.2]?).getD st.1, st.2 ++ [t])

private def traceStep (nOf : ℕ → ℕ) (g : ℕ → ℕ → List Bool → ℚ)
    (cert : WinCert) (r : ℕ) (ρ_prev : List Bool) (s k : ℕ) : WinNode × List ℕ :=
  Nat.rec (initNode cert, []) (fun _ st ↦ (stepTrace nOf g cert r ρ_prev s st).getD st) k

private def traceCertLevel (nOf : ℕ → ℕ) (g : ℕ → ℕ → List Bool → ℚ)
    (certOf : ℕ → WinCert) (r : ℕ) (ρ_prev : List Bool) (s : ℕ) : WinNode × List ℕ :=
  traceStep nOf g (certOf r) r ρ_prev s (2 ^ nOf r)

private def activeWord (nOf : ℕ → ℕ) (g : ℕ → ℕ → List Bool → ℚ)
    (certOf : ℕ → WinCert) (r : ℕ) (ρ_prev : List Bool) (s : ℕ) : List Bool :=
  ρ_prev ++ ((traceCertLevel nOf g certOf r ρ_prev s).1.strings.reverse[0]?.getD [])

private def activePath (nOf : ℕ → ℕ) (g : ℕ → ℕ → List Bool → ℚ) (certOf : ℕ → WinCert) :
    ℕ → ℕ → List Bool
  | 0, s => activeWord nOf g certOf 0 [] s
  | r + 1, s => activeWord nOf g certOf (r + 1) (activePath nOf g certOf r s) s

private lemma computable_canStepAt {nOf : ℕ → ℕ} (hnOf : Computable nOf)
    {g : ℕ → ℕ → List Bool → ℚ}
    (hg : Computable fun p : (ℕ × ℕ) × List Bool ↦ g p.1.1 p.1.2 p.2) :
    Computable fun q : (ℕ × List Bool × List ℕ × WinNode) × ℕ ↦
      canStepAt nOf g q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 := by
  let Q := (ℕ × List Bool × List ℕ × WinNode) × ℕ
  have hr : Computable fun q : Q ↦ q.1.1 := fst.comp fst
  have hρ : Computable fun q : Q ↦ q.1.2.1 := fst.comp (snd.comp fst)
  have hts : Computable fun q : Q ↦ q.1.2.2.1 := fst.comp (snd.comp (snd.comp fst))
  have hu : Computable fun q : Q ↦ q.1.2.2.2 := snd.comp (snd.comp (snd.comp fst))
  have hmin : Computable fun q : Q ↦ decide (nextTimeMin q.1.2.2.1 ≤ q.2) :=
    (Primrec.nat_le.decide.to_comp.comp (computable_nextTimeMin.comp hts) snd).of_eq fun _ ↦ rfl
  have hcatch : Computable fun q : Q ↦
      catchBool nOf g q.1.1 q.1.2.1 q.2 q.1.2.2.2.strings :=
    ((computable_catchBool hnOf hg).comp
      ((hr.pair (hρ.pair snd)).pair (computable_winNodeStrings.comp hu))).of_eq fun _ ↦ rfl
  have hev : Computable fun z : Q × (RatBox (ℕ × ℕ × List Bool) × List Bool × ℕ) ↦
      evalBoxAt nOf g z.1.1.1 z.1.1.2.1 z.1.1.2.2.1 z.1.2 z.2.1 :=
    ((computable_evalBoxAt hnOf hg).comp
      (((hr.comp fst).pair ((hρ.comp fst).pair ((hts.comp fst).pair (snd.comp fst)))).pair
        (fst.comp snd))).of_eq fun _ ↦ rfl
  have hany : Computable fun q : Q ↦ q.1.2.2.2.branches.any
      (fun br ↦ evalBoxAt nOf g q.1.1 q.1.2.1 q.1.2.2.1 q.2 br.1) :=
    (computable_list_any (computable_winNodeBranches.comp hu) hev).of_eq fun _ ↦ rfl
  exact (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp hmin hcatch) hany).of_eq fun _ ↦ rfl

private lemma computable_stepTrace {nOf : ℕ → ℕ} (hnOf : Computable nOf)
    {g : ℕ → ℕ → List Bool → ℚ}
    (hg : Computable fun p : (ℕ × ℕ) × List Bool ↦ g p.1.1 p.1.2 p.2) :
    Computable fun q : (WinCert × ℕ × List Bool × ℕ) × (WinNode × List ℕ) ↦
      stepTrace nOf g q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 := by
  let Q := (WinCert × ℕ × List Bool × ℕ) × (WinNode × List ℕ)
  have hcert : Computable fun q : Q ↦ q.1.1 := fst.comp fst
  have hr : Computable fun q : Q ↦ q.1.2.1 := fst.comp (snd.comp fst)
  have hρ : Computable fun q : Q ↦ q.1.2.2.1 := fst.comp (snd.comp (snd.comp fst))
  have hs : Computable fun q : Q ↦ q.1.2.2.2 := snd.comp (snd.comp (snd.comp fst))
  have hu : Computable fun q : Q ↦ q.2.1 := fst.comp snd
  have hts : Computable fun q : Q ↦ q.2.2 := snd.comp snd
  have hrange : Computable fun q : Q ↦ List.range (q.1.2.2.2 + 1) :=
    (Primrec.list_range.to_comp.comp (Primrec.succ.to_comp.comp hs)).of_eq fun _ ↦ rfl
  have hcan : Computable fun p : Q × ℕ ↦
      canStepAt nOf g p.1.1.2.1 p.1.1.2.2.1 p.1.2.2 p.1.2.1 p.2 :=
    ((computable_canStepAt hnOf hg).comp
      (((hr.comp fst).pair ((hρ.comp fst).pair ((hts.comp fst).pair (hu.comp fst)))).pair
        snd)).of_eq fun _ ↦ rfl
  have hfindT : Computable fun q : Q ↦ (List.range (q.1.2.2.2 + 1)).find?
      (canStepAt nOf g q.1.2.1 q.1.2.2.1 q.2.2 q.2.1) :=
    (computable_list_find? hrange hcan).of_eq fun _ ↦ rfl
  have hevBr : Computable fun z : (Q × ℕ) × (RatBox (ℕ × ℕ × List Bool) × List Bool × ℕ) ↦
      evalBoxAt nOf g z.1.1.1.2.1 z.1.1.1.2.2.1 z.1.1.2.2 z.1.2 z.2.1 :=
    ((computable_evalBoxAt hnOf hg).comp
      (((hr.comp (fst.comp fst)).pair ((hρ.comp (fst.comp fst)).pair
        ((hts.comp (fst.comp fst)).pair (snd.comp fst)))).pair (fst.comp snd))).of_eq fun _ ↦ rfl
  have hfindBr : Computable fun p : Q × ℕ ↦ p.1.2.1.branches.find?
      (fun br ↦ evalBoxAt nOf g p.1.1.2.1 p.1.1.2.2.1 p.1.2.2 p.2 br.1) :=
    (computable_list_find? (computable_winNodeBranches.comp (hu.comp fst)) hevBr).of_eq fun _ ↦ rfl
  have hmk : Computable fun z : (Q × ℕ) × (RatBox (ℕ × ℕ × List Bool) × List Bool × ℕ) ↦
      ((z.1.1.1.1[z.2.2.2]?).getD z.1.1.2.1, z.1.1.2.2 ++ [z.1.2]) :=
    (Primrec.option_getD.to_comp.comp
      (list_getElem?.comp (hcert.comp (fst.comp fst)) (snd.comp (snd.comp snd)))
      (hu.comp (fst.comp fst))).pair
      (Primrec.list_append.to_comp.comp (hts.comp (fst.comp fst))
        (Primrec.list_cons.to_comp.comp (snd.comp fst) (Computable.const ([] : List ℕ))))
  have hmap : Computable fun p : Q × ℕ ↦
      (p.1.2.1.branches.find?
        (fun br ↦ evalBoxAt nOf g p.1.1.2.1 p.1.1.2.2.1 p.1.2.2 p.2 br.1)).map
        fun br ↦ ((p.1.1.1[br.2.2]?).getD p.1.2.1, p.1.2.2 ++ [p.2]) :=
    (Computable.option_map hfindBr hmk.to₂).of_eq fun _ ↦ rfl
  refine (Computable.option_casesOn hfindT (Computable.const (none : Option (WinNode × List ℕ)))
    hmap.to₂).of_eq fun q ↦ ?_
  dsimp only [stepTrace]
  cases (List.range (q.1.2.2.2 + 1)).find? (canStepAt nOf g q.1.2.1 q.1.2.2.1 q.2.2 q.2.1) <;> rfl

private lemma computable_activeWord {nOf : ℕ → ℕ} (hnOf : Computable nOf)
    {g : ℕ → ℕ → List Bool → ℚ}
    (hg : Computable fun p : (ℕ × ℕ) × List Bool ↦ g p.1.1 p.1.2 p.2)
    {certOf : ℕ → WinCert} (hcert : Computable certOf) :
    Computable fun q : (ℕ × List Bool) × ℕ ↦ activeWord nOf g certOf q.1.1 q.1.2 q.2 := by
  let P := (ℕ × List Bool) × ℕ
  let S := P × ℕ
  have hinit : Computable fun s : S ↦ (initNode (certOf s.1.1.1), ([] : List ℕ)) :=
    ((computable_initNode.comp (hcert.comp (fst.comp (fst.comp fst)))).pair
      (Computable.const ([] : List ℕ))).of_eq fun _ ↦ rfl
  have hstArg : Computable fun z : S × ℕ × (WinNode × List ℕ) ↦
      ((certOf z.1.1.1.1, z.1.1.1.1, z.1.1.1.2, z.1.1.2), z.2.2) :=
    ((hcert.comp (fst.comp (fst.comp (fst.comp fst)))).pair
      ((fst.comp (fst.comp (fst.comp fst))).pair
        ((snd.comp (fst.comp (fst.comp fst))).pair (snd.comp (fst.comp fst))))).pair
      (snd.comp snd)
  have hst : Computable fun z : S × ℕ × (WinNode × List ℕ) ↦
      (stepTrace nOf g (certOf z.1.1.1.1) z.1.1.1.1 z.1.1.1.2 z.1.1.2 z.2.2).getD z.2.2 :=
    (Primrec.option_getD.to_comp.comp
      ((computable_stepTrace hnOf hg).comp hstArg) (snd.comp snd)).of_eq fun _ ↦ rfl
  have hrec : Computable fun s : S ↦
      traceStep nOf g (certOf s.1.1.1) s.1.1.1 s.1.1.2 s.1.2 s.2 :=
    (Computable.nat_rec snd hinit hst.to₂).of_eq fun s ↦ by
      induction s.2 with
      | zero => rfl
      | succ k ih =>
        change _ = (stepTrace _ _ _ _ _ _ (traceStep _ _ _ _ _ _ k)).getD _; rw [← ih]
  have htwo : Computable (fun n : ℕ ↦ 2 ^ n) :=
    (Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp Primrec.snd (Primrec.const 2)).to₂).to_comp.of_eq
      fun n ↦ by induction n with | zero => rfl | succ n ih => simp [Nat.pow_succ, ih]
  have hfuel : Computable fun q : P ↦ 2 ^ nOf q.1.1 :=
    (htwo.comp (hnOf.comp (fst.comp fst))).of_eq fun _ ↦ rfl
  have htr : Computable fun q : P ↦ traceCertLevel nOf g certOf q.1.1 q.1.2 q.2 :=
    (hrec.comp ((Computable.id (α := P)).pair hfuel)).of_eq fun _ ↦ rfl
  have hlast : Computable fun q : P ↦
      ((traceCertLevel nOf g certOf q.1.1 q.1.2 q.2).1.strings.reverse[0]?.getD []) :=
    (Primrec.option_getD.to_comp.comp (list_getElem?.comp
      (Primrec.list_reverse.to_comp.comp (computable_winNodeStrings.comp (fst.comp htr)))
      (Computable.const 0)) (Computable.const ([] : List Bool))).of_eq fun _ ↦ rfl
  exact (Primrec.list_append.to_comp.comp (snd.comp fst) hlast).of_eq fun _ ↦ rfl

private lemma computable₂_activePath {nOf : ℕ → ℕ} (hnOf : Computable nOf)
    {g : ℕ → ℕ → List Bool → ℚ}
    (hg : Computable fun p : (ℕ × ℕ) × List Bool ↦ g p.1.1 p.1.2 p.2)
    {certOf : ℕ → WinCert} (hcert : Computable certOf) :
    Computable₂ (activePath nOf g certOf) := by
  have haw := computable_activeWord hnOf hg hcert
  have h0 : Computable fun p : ℕ × ℕ ↦ activeWord nOf g certOf 0 [] p.2 :=
    (haw.comp (((Computable.const 0).pair (Computable.const ([] : List Bool))).pair
      (Computable.snd (α := ℕ) (β := ℕ)))).of_eq fun _ ↦ rfl
  have hs : Computable fun z : (ℕ × ℕ) × (ℕ × List Bool) ↦
      activeWord nOf g certOf (z.2.1 + 1) z.2.2 z.1.2 :=
    (haw.comp (((Primrec.succ.to_comp.comp (fst.comp snd)).pair (snd.comp snd)).pair
      (snd.comp fst))).of_eq fun _ ↦ rfl
  refine Computable₂.mk <|
    (Computable.nat_rec (Computable.fst (α := ℕ) (β := ℕ)) h0 hs.to₂).of_eq fun ⟨r, s⟩ ↦ ?_
  induction r with
  | zero => rfl
  | succ r ih => change _ = activeWord nOf g certOf (r + 1) _ s; rw [← ih]

end ComputabilityHelpers

private lemma length_le_two_pow_of_nodup {n : ℕ} {A : List (List Bool)}
    (hnodup : A.Nodup) (hA : ∀ σ ∈ A, σ.length = n) : A.length ≤ 2 ^ n := by
  rw [← List.toFinset_card_of_nodup hnodup, ← card_stringsOfLength n]
  exact Finset.card_le_card fun σ hσ ↦ mem_stringsOfLength.mpr (hA σ (List.mem_toFinset.mp hσ))

private lemma last_reverse_getD_eq {l : List (List Bool)} (hne : l ≠ []) :
    l.reverse[0]?.getD [] = l.getLast hne := by
  cases l using List.reverseRecOn with
  | nil => exact absurd rfl hne
  | append_singleton _ _ => simp

private lemma sublist_range_of_pairwise :
    ∀ (m : ℕ) (l : List ℕ), l.Pairwise (· < ·) → (∀ x ∈ l, x < m) → l.Sublist (List.range m)
  | _, [], _, _ => List.nil_sublist _
  | 0, x :: _, _, hb => absurd (hb x List.mem_cons_self) (Nat.not_lt_zero x)
  | m + 1, l, hl, hb => by
    cases l using List.reverseRecOn with
    | nil => exact List.nil_sublist _
    | append_singleton l₀ x =>
      have hpw := List.pairwise_append.mp hl
      have hx : x < m + 1 := hb x (by simp)
      rw [List.range_succ]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hx) with hlt | hxm
      · refine (sublist_range_of_pairwise m (l₀ ++ [x]) hl fun y hy ↦ ?_).trans
          (List.sublist_append_left _ _)
        rcases List.mem_append.mp hy with hy₀ | hy₁
        · exact (hpw.2.2 y hy₀ x (List.mem_singleton.mpr rfl)).trans hlt
        · rw [List.mem_singleton] at hy₁; exact hy₁ ▸ hlt
      · have hx_eq : x = m := hxm
        rw [hx_eq] at hpw ⊢
        exact (sublist_range_of_pairwise m l₀ hpw.1 fun y hy ↦
          hpw.2.2 y hy m (List.mem_singleton.mpr rfl)).append (List.Sublist.refl [m])

private lemma list_map_sublist_ofFn {α : Type*} (f : ℕ → α) {m : ℕ} {l : List ℕ}
    (hpw : l.Pairwise (· < ·)) (hb : ∀ x ∈ l, x < m) :
    (l.map f).Sublist (List.ofFn (fun i : Fin m ↦ f i.1)) := by
  have hof : List.ofFn (fun i : Fin m ↦ f i.1) = (List.range m).map f :=
    List.ext_getElem (by simp) fun i h₁ h₂ ↦ by simp
  rw [hof]; exact (sublist_range_of_pairwise m l hpw hb).map f

private lemma list_range_find?_mono {p : ℕ → Bool} {s₁ s₂ t : ℕ} (hs : s₁ ≤ s₂)
    (hf : (List.range (s₁ + 1)).find? p = some t) :
    (List.range (s₂ + 1)).find? p = some t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [show s₁ + d + 1 = (s₁ + 1) + d by omega, List.range_add, List.find?_append, hf]; rfl

private lemma traceStep_succ (nOf : ℕ → ℕ) (g : ℕ → ℕ → List Bool → ℚ) (cert : WinCert)
    (r : ℕ) (ρ_prev : List Bool) (s k : ℕ) :
    traceStep nOf g cert r ρ_prev s (k + 1) =
      (stepTrace nOf g cert r ρ_prev s (traceStep nOf g cert r ρ_prev s k)).getD
        (traceStep nOf g cert r ρ_prev s k) := rfl

private noncomputable def evalFAtReal (nOf : ℕ → ℕ) (g : ℕ → ℕ → List Bool → ℚ)
    (r : ℕ) (ρ_prev : List Bool) (ts : List ℕ) (t : ℕ) (z : ℕ × ℕ × List Bool) : ℝ :=
  (evalFAtRat nOf g r ρ_prev ts t z : ℝ)

private lemma evalBoxAt_eq_true_iff (nOf : ℕ → ℕ) (g : ℕ → ℕ → List Bool → ℚ)
    (r : ℕ) (ρ_prev : List Bool) (ts : List ℕ) (t : ℕ) (B : RatBox (ℕ × ℕ × List Bool)) :
    evalBoxAt nOf g r ρ_prev ts t B = true ↔
      evalRatBox (evalFAtReal nOf g r ρ_prev ts t) B := by
  simp only [evalBoxAt, evalRatBox_iff, evalRatBound_iff, evalFAtReal, List.all_eq_true,
    Bool.and_eq_true, Option.all_eq_true, Option.mem_def, decide_eq_true_eq, Rat.cast_lt]

private lemma evalFAtReal_mem_compactCube {nOf : ℕ → ℕ} {g : ℕ → ℕ → List Bool → ℚ}
    {r : ℕ} {ρ_prev : List Bool} {ts : List ℕ} {t : ℕ}
    (hsm_g : ∀ (j : Fin (r + 1)) (t' : ℕ), IsSupermartingale (fun σ ↦ (g j.1 t' σ : ℝ)))
    (hroot : ∀ t' : ℕ, ∑ j : Fin (r + 1), scaleRat nOf j.1 * g j.1 t' ρ_prev ≤ certCBox r) :
    evalFAtReal nOf g r ρ_prev ts t ∈ compactCube (boundRoot (certCBox r)) := by
  rw [mem_compactCube_iff]; rintro ⟨i, j, τ⟩
  dsimp only [evalFAtReal, evalFAtRat]
  split_ifs with hj
  · have hM := hsm_g ⟨j, hj⟩ (ts[i]?.getD t)
    have hshift := isSupermartingale_shift hM ρ_prev
    have hsc : (0 : ℝ) ≤ scaleRat nOf j := Rat.cast_nonneg.mpr (scaleRat_pos nOf j).le
    have hterm_le :
        (scaleRat nOf j : ℝ) * (g j (ts[i]?.getD t) ρ_prev : ℝ) ≤ (certCBox r : ℝ) := by
      have hle := Finset.single_le_sum (fun j' _ ↦ mul_nonneg
        (Rat.cast_nonneg.mpr (scaleRat_pos nOf j'.1).le)
        ((hsm_g j' (ts[i]?.getD t)).nonneg ρ_prev)) (Finset.mem_univ (⟨j, hj⟩ : Fin (r + 1)))
      have hrc := Rat.cast_le (K := ℝ).mpr (hroot (ts[i]?.getD t))
      push_cast at hrc; exact hle.trans hrc
    rw [Rat.cast_mul]; refine ⟨mul_nonneg hsc (hM.nonneg (ρ_prev ++ τ)), ?_⟩
    rw [boundRoot_apply]; push_cast
    calc (scaleRat nOf j : ℝ) * (g j (ts[i]?.getD t) (ρ_prev ++ τ) : ℝ)
        ≤ (scaleRat nOf j : ℝ) * ((2 : ℝ) ^ τ.length * (g j (ts[i]?.getD t) ρ_prev : ℝ)) :=
          mul_le_mul_of_nonneg_left (by simpa using hshift.le_two_pow_mul_nil τ) hsc
      _ = (2 : ℝ) ^ τ.length *
            ((scaleRat nOf j : ℝ) * (g j (ts[i]?.getD t) ρ_prev : ℝ)) := by ring
      _ ≤ (2 : ℝ) ^ τ.length * max (certCBox r : ℝ) 1 :=
          mul_le_mul_of_nonneg_left (hterm_le.trans (le_max_left _ _)) (by positivity)
  · simp only [Rat.cast_zero]; exact ⟨le_rfl, Rat.cast_nonneg.mpr (boundRoot_nonneg _ _)⟩

private lemma initNode_spec {R : ℕ × ℕ × ℕ × RatBox (ℕ × List Bool) → Prop}
    {lvl k : ℕ} {c_box d : ℚ} {n : ℕ} {ε : ℚ} {cert : WinCert}
    (hcert : ValidWinCert R lvl k c_box d n ε cert) :
    initNode cert ∈ cert ∧ (initNode cert).strings.Nodup ∧ (initNode cert).strings.length = 1 ∧
      (∀ τ ∈ (initNode cert).strings, τ.length = n) ∧ (initNode cert).guardBox = [] ∧
      ((initNode cert).strings.dedup.length : ℚ) * (2 : ℚ)⁻¹ ^ n ≤ ε := by
  obtain ⟨⟨root, hroot_get, hroot_str, hroot_gd⟩, hnodes⟩ := validWinCert_iff.mp hcert
  have hroot_valid := validWinNode_iff.mp (hnodes root (List.mem_of_getElem? hroot_get))
  have hzero_cube : (0 : (ℕ × ℕ × List Bool) → ℝ) ∈ compactCube (boundRoot c_box) :=
    mem_compactCube_iff.mpr fun z ↦ ⟨le_rfl, Rat.cast_nonneg.mpr (boundRoot_nonneg c_box z)⟩
  obtain ⟨B, hB_mem, _⟩ := Set.mem_iUnion₂.mp
    ((coversCompactCube_eq_true_iff (boundRoot_nonneg c_box) _).mp hroot_valid.2.2.2 hzero_cube)
  simp only [List.mem_append, List.mem_map] at hB_mem
  have hbr_ne : root.branches ≠ [] := by
    rcases hB_mem with (hc | hb) | ⟨br, hbr, _⟩
    · simp [hroot_gd, complBoxes_def] at hc
    · have hbad := hroot_valid.2.1 B hb; rw [badOrWonBox_iff] at hbad; simp [hroot_str] at hbad
    · exact List.ne_nil_of_mem hbr
  cases hbr0 : root.branches[0]? with
  | none =>
    exact absurd (List.getElem?_eq_none_iff.mp hbr0)
      (by have := List.length_pos_of_ne_nil hbr_ne; omega)
  | some br₀ =>
    obtain ⟨hgd, hlen, _, hcost, child, hch_get, hch_str, hch_gd⟩ :=
      validWinBranch_iff.mp (hroot_valid.2.2.1 br₀ (List.mem_of_getElem? hbr0))
    have hgd_nil : br₀.1 = [] := List.eq_nil_iff_forall_not_mem.mpr fun b hb ↦ by
      rw [List.all_eq_true] at hgd; have hlt := decide_eq_true_eq.mp (hgd b hb)
      rw [hroot_str] at hlt; exact Nat.not_lt_zero _ hlt
    have hinit : initNode cert = child := by simp [initNode, hroot_get, hbr0, hch_get]
    rw [hinit, hch_str, hroot_str, List.nil_append, hch_gd, hgd_nil]
    rw [hroot_str] at hcost
    refine ⟨List.mem_of_getElem? hch_get, List.nodup_singleton _, rfl,
      fun τ hτ ↦ (List.mem_singleton.mp hτ) ▸ hlen, rfl, by simpa using hcost⟩

private structure TraceInv (nOf : ℕ → ℕ) (g : ℕ → ℕ → List Bool → ℚ)
    (cert : WinCert) (r : ℕ) (ρ_prev : List Bool) (s : ℕ) (st : WinNode × List ℕ) : Prop where
  mem_cert : st.1 ∈ cert
  nodup : st.1.strings.Nodup
  str_len : ∀ τ ∈ st.1.strings, τ.length = nOf r
  len_eq : st.1.strings.length = st.2.length + 1
  cost_le : (st.1.strings.dedup.length : ℚ) * (2 : ℚ)⁻¹ ^ nOf r ≤ certEps r
  ts_pw : st.2.Pairwise (· < ·)
  ts_le : ∀ t ∈ st.2, t ≤ s
  gd_lt : ∀ b ∈ st.1.guardBox, b.1.1 < st.2.length
  gd_eval : ∀ t_any : ℕ,
    evalClosedRatBox (evalFAtReal nOf g r ρ_prev st.2 t_any) st.1.guardBox
  past_catch : ∀ (r' : ℕ) (hr' : r' < st.2.length) (i : ℕ) (hi : i ≤ r'),
    ∃ τ : List Bool, τ <+: st.1.strings[i]'(by omega) ∧
      certDThresh r ≤ sumUpTo nOf g r st.2[r'] (ρ_prev ++ τ)

private lemma lt_of_mem_of_nextTimeMin_le {ts : List ℕ} {t : ℕ}
    (hpw : ts.Pairwise (· < ·)) (hmin : nextTimeMin ts ≤ t) : ∀ x ∈ ts, x < t := by
  cases ts using List.reverseRecOn with
  | nil => intro _ h; exact nomatch h
  | append_singleton ts₀ last =>
    have hpw' := List.pairwise_append.mp hpw
    have hlast : last + 1 ≤ t := by rw [nextTimeMin_eq, List.getLast?_concat] at hmin; exact hmin
    intro x hx
    rcases List.mem_append.mp hx with hx₀ | hx₁
    · exact (hpw'.2.2 x hx₀ last (List.mem_singleton.mpr rfl)).trans hlast
    · rw [List.mem_singleton] at hx₁; omega

private lemma stepTrace_some_spec {nOf : ℕ → ℕ} {g : ℕ → ℕ → List Bool → ℚ}
    {cert : WinCert} {r : ℕ} {ρ_prev : List Bool} {s : ℕ} {st st' : WinNode × List ℕ}
    (hsome : stepTrace nOf g cert r ρ_prev s st = some st') :
    ∃ t br, t ≤ s ∧ canStepAt nOf g r ρ_prev st.2 st.1 t = true ∧
      br ∈ st.1.branches ∧ evalBoxAt nOf g r ρ_prev st.2 t br.1 = true ∧
      st' = ((cert[br.2.2]?).getD st.1, st.2 ++ [t]) := by
  dsimp only [stepTrace] at hsome
  cases hft : (List.range (s + 1)).find? (canStepAt nOf g r ρ_prev st.2 st.1) with
  | none => simp [hft] at hsome
  | some t =>
    cases hfbr : st.1.branches.find? (fun br ↦ evalBoxAt nOf g r ρ_prev st.2 t br.1) with
    | none => simp [hft, hfbr] at hsome
    | some br =>
      simp only [hft, hfbr, Option.bind_some, Option.map_some, Option.some.injEq] at hsome
      exact ⟨t, br, Nat.le_of_lt_succ (List.mem_range.mp (List.mem_of_find?_eq_some hft)),
        List.find?_some hft, List.mem_of_find?_eq_some hfbr,
        List.find?_some (p := fun br : RatBox (ℕ × ℕ × List Bool) × List Bool × ℕ ↦
          evalBoxAt nOf g r ρ_prev st.2 t br.1) hfbr, hsome.symm⟩

private lemma traceStep_inv {R : ℕ × ℕ × ℕ × RatBox (ℕ × List Bool) → Prop}
    {lvlOf nOf : ℕ → ℕ} {g : ℕ → ℕ → List Bool → ℚ} {cert : WinCert}
    {r : ℕ} (ρ_prev : List Bool) (s : ℕ)
    (hcert : ValidWinCert R (lvlOf r) (r + 1) (certCBox r) (certDThresh r) (nOf r)
      (certEps r) cert) :
    ∀ k : ℕ, TraceInv nOf g cert r ρ_prev s (traceStep nOf g cert r ρ_prev s k) := by
  intro k; induction k with
  | zero =>
    obtain ⟨hmem, hnd, hlen1, hstr, hgd, hcost⟩ := initNode_spec hcert
    refine ⟨hmem, hnd, hstr, by simp [traceStep, hlen1], hcost, List.Pairwise.nil,
      (fun _ h ↦ nomatch h), fun b hb ↦ by simp [traceStep, hgd] at hb,
      fun _ ↦ by simp [traceStep, hgd], fun _ h ↦ nomatch h⟩
  | succ k ih =>
    rw [traceStep_succ]; set st := traceStep nOf g cert r ρ_prev s k
    cases hst : stepTrace nOf g cert r ρ_prev s st with
    | none => exact ih
    | some st' =>
      obtain ⟨t, br, ht_le, hcan, hbr_mem, hev_br, hst_eq⟩ := stepTrace_some_spec hst
      rw [hst_eq, Option.getD_some]
      simp only [canStepAt, Bool.and_eq_true, decide_eq_true_eq] at hcan
      have hnode := validWinNode_iff.mp ((validWinCert_iff.mp hcert).2 st.1 ih.mem_cert)
      obtain ⟨hbr_gd, hbr_len, hbr_nin, hbr_cost, child, hch_get, hch_str, hch_gd⟩ :=
        validWinBranch_iff.mp (hnode.2.2.1 br hbr_mem)
      rw [show (cert[br.2.2]?).getD st.1 = child by simp [hch_get]]
      have hnd' : child.strings.Nodup := hch_str ▸ List.nodup_append.mpr
        ⟨ih.nodup, List.nodup_singleton _, fun a ha b hb heq ↦
          hbr_nin ((heq.trans (List.mem_singleton.mp hb)) ▸ ha)⟩
      have hcost' : (child.strings.dedup.length : ℚ) * (2 : ℚ)⁻¹ ^ nOf r ≤ certEps r := by
        have h1 : child.strings.dedup.length = (br.2.1 :: st.1.strings).dedup.length := by
          rw [hnd'.dedup, List.dedup_cons_of_notMem hbr_nin, ih.nodup.dedup, hch_str]; simp
        simpa [h1] using hbr_cost
      have hlt_all := lt_of_mem_of_nextTimeMin_le ih.ts_pw hcan.1.1
      have hgd_lt' : ∀ b ∈ child.guardBox, b.1.1 < (st.2 ++ [t]).length := fun b hb ↦ by
        rw [hch_gd] at hb; rw [List.all_eq_true] at hbr_gd
        have hblt := decide_eq_true_eq.mp (hbr_gd b hb)
        rw [ih.len_eq] at hblt; simpa using hblt
      have heval' : ∀ t_any : ℕ,
          evalClosedRatBox (evalFAtReal nOf g r ρ_prev (st.2 ++ [t]) t_any) child.guardBox := by
        intro t_any; rw [hch_gd]
        refine evalRatBox.to_closed (evalRatBox_iff.mpr fun b hb ↦ ?_)
        have hbox_t := evalRatBox_iff.mp ((evalBoxAt_eq_true_iff _ _ _ _ _ _ _).mp hev_br) b hb
        have hblt := hgd_lt' b (hch_gd ▸ hb)
        simp only [List.length_append, List.length_singleton] at hblt
        have hget_eq : (st.2 ++ [t])[b.1.1]?.getD t_any = st.2[b.1.1]?.getD t := by
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hblt) with hlt | heq
          · simp [hlt, List.getElem?_append_left]
          · simp [heq]
        have hfun_eq : evalFAtReal nOf g r ρ_prev (st.2 ++ [t]) t_any b.1 =
            evalFAtReal nOf g r ρ_prev st.2 t b.1 := by simp [evalFAtReal, evalFAtRat, hget_eq]
        rw [evalRatBound_iff] at hbox_t ⊢; simpa [hfun_eq] using hbox_t
      refine ⟨List.mem_of_getElem? hch_get, hnd', fun τ hτ ↦ ?_,
        by simp [hch_str, ih.len_eq], hcost',
        List.pairwise_append.mpr ⟨ih.ts_pw, List.pairwise_singleton _ _,
          fun x hx y hy ↦ (List.mem_singleton.mp hy) ▸ hlt_all x hx⟩,
        fun x hx ↦ ?_, hgd_lt', heval', fun r' hr' i hi ↦ ?_⟩
      · rw [hch_str, List.mem_append, List.mem_singleton] at hτ
        exact hτ.elim (ih.str_len τ) (fun h ↦ h ▸ hbr_len)
      · rcases List.mem_append.mp hx with hx | hx
        · exact ih.ts_le x hx
        · exact (List.mem_singleton.mp hx) ▸ ht_le
      · dsimp only at hr'; simp only [List.length_append, List.length_singleton] at hr'
        have hi_st : i < st.1.strings.length := by rw [ih.len_eq]; omega
        rw [show child.strings[i]'(by rw [hch_str, List.length_append]; omega) =
            st.1.strings[i]'hi_st by simp [hch_str, List.getElem_append_left hi_st]]
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hr') with hlt | rfl
        · rw [List.getElem_append_left hlt]; exact ih.past_catch r' hlt i hi
        · have hget_t : (st.2 ++ [t])[st.2.length]'(by simp) = t := by simp
          rw [hget_t]
          exact (catchBool_eq_true_iff _ _ _ _ _ _).mp hcan.1.2 _ (List.getElem_mem hi_st)

private lemma stepTrace_some_strings {R : ℕ × ℕ × ℕ × RatBox (ℕ × List Bool) → Prop}
    {lvlOf nOf : ℕ → ℕ} {g : ℕ → ℕ → List Bool → ℚ} {cert : WinCert}
    {r : ℕ} {ρ_prev : List Bool} {s : ℕ} {st st' : WinNode × List ℕ}
    (hcert : ValidWinCert R (lvlOf r) (r + 1) (certCBox r) (certDThresh r) (nOf r)
      (certEps r) cert)
    (hmem : st.1 ∈ cert) (hsome : stepTrace nOf g cert r ρ_prev s st = some st') :
    ∃ σ : List Bool, st'.1.strings = st.1.strings ++ [σ] := by
  obtain ⟨_, br, _, _, hbr_mem, _, rfl⟩ := stepTrace_some_spec hsome
  have hnode := validWinNode_iff.mp ((validWinCert_iff.mp hcert).2 st.1 hmem)
  obtain ⟨_, _, _, _, child, hch_get, hch_str, _⟩ := validWinBranch_iff.mp (hnode.2.2.1 br hbr_mem)
  exact ⟨br.2.1, by simp [hch_get, hch_str]⟩

private lemma traceCertLevel_halted {R : ℕ × ℕ × ℕ × RatBox (ℕ × List Bool) → Prop}
    {lvlOf nOf : ℕ → ℕ} {g : ℕ → ℕ → List Bool → ℚ} {certOf : ℕ → WinCert}
    {r : ℕ} (ρ_prev : List Bool) (s : ℕ)
    (hcert : ValidWinCert R (lvlOf r) (r + 1) (certCBox r) (certDThresh r) (nOf r) (certEps r)
      (certOf r)) :
    stepTrace nOf g (certOf r) r ρ_prev s (traceCertLevel nOf g certOf r ρ_prev s) = none := by
  have hprog : ∀ k : ℕ,
      stepTrace nOf g (certOf r) r ρ_prev s (traceStep nOf g (certOf r) r ρ_prev s k) = none ∨
        k + 1 ≤ (traceStep nOf g (certOf r) r ρ_prev s k).1.strings.length := by
    intro k; induction k with
    | zero =>
      right; have := (traceStep_inv (g := g) ρ_prev s hcert 0).len_eq
      simp only [traceStep] at this ⊢; omega
    | succ k ih =>
      rcases ih with hnone | hlen
      · left; rw [traceStep_succ, hnone]; exact hnone
      · cases hst : stepTrace nOf g (certOf r) r ρ_prev s
            (traceStep nOf g (certOf r) r ρ_prev s k) with
        | none => left; rw [traceStep_succ, hst]; exact hst
        | some st' =>
          right; obtain ⟨σ, hσ⟩ := stepTrace_some_strings hcert
            (traceStep_inv (g := g) ρ_prev s hcert k).mem_cert hst
          rw [traceStep_succ, hst, Option.getD_some, hσ, List.length_append, List.length_singleton]
          omega
  rcases hprog (2 ^ nOf r) with hnone | hlen
  · exact hnone
  · have hinv := traceStep_inv (g := g) ρ_prev s hcert (2 ^ nOf r)
    exact absurd (hlen.trans (length_le_two_pow_of_nodup hinv.nodup hinv.str_len)) (by omega)

private lemma stepTrace_mono_of_some {nOf : ℕ → ℕ} {g : ℕ → ℕ → List Bool → ℚ}
    {cert : WinCert} {r : ℕ} {ρ_prev : List Bool} {s₁ s₂ : ℕ} {st st' : WinNode × List ℕ}
    (hs : s₁ ≤ s₂) (hsome : stepTrace nOf g cert r ρ_prev s₁ st = some st') :
    stepTrace nOf g cert r ρ_prev s₂ st = some st' := by
  dsimp only [stepTrace] at hsome ⊢
  cases hft : (List.range (s₁ + 1)).find? (canStepAt nOf g r ρ_prev st.2 st.1) with
  | none => simp [hft] at hsome
  | some t => rw [list_range_find?_mono hs hft]; simpa [hft] using hsome

private lemma traceCertLevel_mono {R : ℕ × ℕ × ℕ × RatBox (ℕ × List Bool) → Prop}
    {lvlOf nOf : ℕ → ℕ} {g : ℕ → ℕ → List Bool → ℚ} {certOf : ℕ → WinCert}
    {r : ℕ} (ρ_prev : List Bool) {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂)
    (hcert : ValidWinCert R (lvlOf r) (r + 1) (certCBox r) (certDThresh r) (nOf r) (certEps r)
      (certOf r)) :
    (traceCertLevel nOf g certOf r ρ_prev s₁).1.strings <+:
        (traceCertLevel nOf g certOf r ρ_prev s₂).1.strings ∧
      (traceCertLevel nOf g certOf r ρ_prev s₁ = traceCertLevel nOf g certOf r ρ_prev s₂ ∨
        (traceCertLevel nOf g certOf r ρ_prev s₁).1.strings.length <
          (traceCertLevel nOf g certOf r ρ_prev s₂).1.strings.length) := by
  suffices hstep : ∀ k : ℕ,
      traceStep nOf g (certOf r) r ρ_prev s₁ k = traceStep nOf g (certOf r) r ρ_prev s₂ k ∨
        (stepTrace nOf g (certOf r) r ρ_prev s₁
            (traceStep nOf g (certOf r) r ρ_prev s₁ k) = none ∧
          (traceStep nOf g (certOf r) r ρ_prev s₁ k).1.strings <+:
            (traceStep nOf g (certOf r) r ρ_prev s₂ k).1.strings ∧
          (traceStep nOf g (certOf r) r ρ_prev s₁ k).1.strings.length <
            (traceStep nOf g (certOf r) r ρ_prev s₂ k).1.strings.length) by
    rcases hstep (2 ^ nOf r) with heq | ⟨_, hpref, hlt⟩
    · exact ⟨by dsimp only [traceCertLevel]; rw [heq], Or.inl heq⟩
    · exact ⟨hpref, Or.inr hlt⟩
  intro k; induction k with
  | zero => left; rfl
  | succ k ih =>
    rcases ih with heq | ⟨hnone, hpref, hlt⟩
    · let st := traceStep nOf g (certOf r) r ρ_prev s₁ k
      cases hs1 : stepTrace nOf g (certOf r) r ρ_prev s₁ st with
      | some st' =>
        left; rw [traceStep_succ, traceStep_succ, ← heq, hs1, stepTrace_mono_of_some hs hs1]
      | none =>
        cases hs2 : stepTrace nOf g (certOf r) r ρ_prev s₂
            (traceStep nOf g (certOf r) r ρ_prev s₂ k) with
        | none => left; rw [traceStep_succ, traceStep_succ, hs1, hs2, heq]
        | some st₂' =>
          right; obtain ⟨σ, hσ⟩ := stepTrace_some_strings hcert
            (traceStep_inv (g := g) ρ_prev s₂ hcert k).mem_cert hs2
          rw [traceStep_succ, traceStep_succ, hs1, hs2, Option.getD_none, Option.getD_some,
            hσ, ← heq]
          exact ⟨hs1, List.prefix_append _ _, by simp⟩
    · right; rw [traceStep_succ, hnone, Option.getD_none, traceStep_succ]
      cases hs2 : stepTrace nOf g (certOf r) r ρ_prev s₂
          (traceStep nOf g (certOf r) r ρ_prev s₂ k) with
      | none => exact ⟨hnone, hpref, hlt⟩
      | some st₂' =>
        obtain ⟨σ, hσ⟩ := stepTrace_some_strings hcert
          (traceStep_inv (g := g) ρ_prev s₂ hcert k).mem_cert hs2
        rw [Option.getD_some, hσ]
        exact ⟨hnone, hpref.trans (List.prefix_append _ _), hlt.trans (by simp)⟩

private lemma traceCertLevel_stabilizes {R : ℕ × ℕ × ℕ × RatBox (ℕ × List Bool) → Prop}
    {lvlOf nOf : ℕ → ℕ} {g : ℕ → ℕ → List Bool → ℚ} {certOf : ℕ → WinCert}
    {r : ℕ} (ρ_prev : List Bool)
    (hcert : ValidWinCert R (lvlOf r) (r + 1) (certCBox r) (certDThresh r) (nOf r) (certEps r)
      (certOf r)) :
    ∃ S : ℕ, ∀ s ≥ S, traceCertLevel nOf g certOf r ρ_prev s =
      traceCertLevel nOf g certOf r ρ_prev S := by
  suffices h : ∀ m s₀ : ℕ,
      2 ^ nOf r - (traceCertLevel nOf g certOf r ρ_prev s₀).1.strings.length ≤ m →
      ∃ S ≥ s₀, ∀ s ≥ S,
        traceCertLevel nOf g certOf r ρ_prev s = traceCertLevel nOf g certOf r ρ_prev S from
    let ⟨S, _, hS⟩ := h (2 ^ nOf r) 0 (Nat.sub_le _ _); ⟨S, hS⟩
  intro m; induction m with
  | zero =>
    intro s₀ hm; refine ⟨s₀, le_rfl, fun s hs ↦ ?_⟩
    rcases (traceCertLevel_mono ρ_prev hs hcert).2 with heq | hlt
    · exact heq.symm
    · have hinv := traceStep_inv (g := g) ρ_prev s hcert (2 ^ nOf r)
      have hb : (traceCertLevel nOf g certOf r ρ_prev s).1.strings.length ≤ 2 ^ nOf r :=
        length_le_two_pow_of_nodup hinv.nodup hinv.str_len
      omega
  | succ m ih =>
    intro s₀ hm
    by_cases hex : ∃ s₁ ≥ s₀, (traceCertLevel nOf g certOf r ρ_prev s₀).1.strings.length <
        (traceCertLevel nOf g certOf r ρ_prev s₁).1.strings.length
    · obtain ⟨s₁, hs₁, hlt⟩ := hex
      obtain ⟨S, hS₁, hS⟩ := ih s₁ (by omega); exact ⟨S, hs₁.trans hS₁, hS⟩
    · refine ⟨s₀, le_rfl, fun s hs ↦ ?_⟩
      rcases (traceCertLevel_mono ρ_prev hs hcert).2 with heq | hlt
      · exact heq.symm
      · exact False.elim (hex ⟨s, hs, hlt⟩)

private lemma stepTrace_ne_none_of_canStepAt {nOf : ℕ → ℕ} {g : ℕ → ℕ → List Bool → ℚ}
    {cert : WinCert} {r : ℕ} {ρ_prev : List Bool} {s : ℕ} {st : WinNode × List ℕ} {t : ℕ}
    (ht : t ≤ s) (hcan : canStepAt nOf g r ρ_prev st.2 st.1 t = true) :
    stepTrace nOf g cert r ρ_prev s st ≠ none := by
  dsimp only [stepTrace]
  cases hft : (List.range (s + 1)).find? (canStepAt nOf g r ρ_prev st.2 st.1) with
  | none => exact absurd hcan ((List.find?_eq_none.mp hft) t (List.mem_range.mpr (by omega)))
  | some t' =>
    have hcan' := List.find?_some hft
    simp only [canStepAt, Bool.and_eq_true, List.any_eq_true] at hcan'
    obtain ⟨br', hbr', hev'⟩ := hcan'.2
    cases hfbr : st.1.branches.find? (fun br ↦ evalBoxAt nOf g r ρ_prev st.2 t' br.1) with
    | none => exact absurd hev' ((List.find?_eq_none.mp hfbr) br' hbr')
    | some _ => simp [hfbr]

private lemma not_catch_of_halted {nOf : ℕ → ℕ} {g : ℕ → ℕ → List Bool → ℚ}
    (hmono : ∀ m σ, Monotone (fun s ↦ g m s σ)) {𝓜 : ℕ → ℕ → Set (List (List Bool → ℝ))}
    (hnd : ∀ lvl j, IsNondecreasingClass (𝓜 lvl j))
    (hHom : ∀ lvl j, IsHomogeneousClass (𝓜 lvl j))
    (hScale : ∀ lvl j, IsScaleClosedClass (𝓜 lvl j))
    (hSub : ∀ lvl j, IsSubsequenceClosedClass (𝓜 lvl j)) {lvlOf : ℕ → ℕ}
    (hmem : ∀ r (j : Fin (r + 1)) (s : ℕ),
      List.ofFn (fun i : Fin (s + 1) ↦ fun σ ↦ (g j.1 i.1 σ : ℝ)) ∈ 𝓜 (lvlOf r) j.1)
    {R : ℕ × ℕ × ℕ × RatBox (ℕ × List Bool) → Prop}
    (hR_spec : ∀ r (j : Fin (r + 1)) (t : ℕ) (L : List (List Bool → ℝ)), L.length = t + 1 →
      (L ∉ 𝓜 (lvlOf r) j.1 ↔
        ∃ B : RatBox (ℕ × List Bool), R (lvlOf r, j.1, t, B) ∧ evalRatBox (approxAt L) B))
    {cert : WinCert} {r : ℕ} {ρ_prev : List Bool} {S : ℕ} {u : WinNode} {ts : List ℕ}
    (hcert : ValidWinCert R (lvlOf r) (r + 1) (certCBox r) (certDThresh r) (nOf r)
      (certEps r) cert)
    (hsm_g : ∀ (j : Fin (r + 1)) (t' : ℕ), IsSupermartingale (fun σ ↦ (g j.1 t' σ : ℝ)))
    (hroot : ∀ t' : ℕ, ∑ j : Fin (r + 1), scaleRat nOf j.1 * g j.1 t' ρ_prev ≤ certCBox r)
    (hinv : TraceInv nOf g cert r ρ_prev S (u, ts))
    (hhalt : ∀ s ≥ S, stepTrace nOf g cert r ρ_prev s (u, ts) = none) (hne : u.strings ≠ []) :
    ∀ (t₀ : ℕ) (τ : List Bool), τ <+: u.strings.getLast hne →
      sumUpTo nOf g r t₀ (ρ_prev ++ τ) < certDThresh r := by
  intro t₀ τ hτ
  let t := max t₀ (nextTimeMin ts); let s := max S t
  have hts_lt : ∀ x ∈ ts, x < t := lt_of_mem_of_nextTimeMin_le hinv.ts_pw (le_max_right t₀ _)
  have hlen_eq : u.strings.length = ts.length + 1 := hinv.len_eq
  let F := evalFAtReal nOf g r ρ_prev ts t
  have hnode := validWinNode_iff.mp ((validWinCert_iff.mp hcert).2 u hinv.mem_cert)
  have hnot_vpc : ¬ ValidPlayClosed (fun j : Fin (r + 1) ↦ 𝓜 (lvlOf r) j.1)
      (certCBox r : ℝ) (certDThresh r : ℝ) u.strings F := by
    intro hvpc
    obtain ⟨B, hB_mem, hB_eval⟩ := Set.mem_iUnion₂.mp
      ((coversCompactCube_eq_true_iff (boundRoot_nonneg (certCBox r)) _).mp hnode.2.2.2
        (evalFAtReal_mem_compactCube hsm_g hroot))
    simp only [List.mem_append, List.mem_map] at hB_mem
    rcases hB_mem with (hcompl | hbad) | ⟨br, hbr_mem, rfl⟩
    · exact (not_evalClosedRatBox_iff.mpr ⟨B, hcompl, hB_eval⟩) (hinv.gd_eval t)
    · exact (not_validPlayClosed_iff_exists_badOrWonBox (hR_spec r) (certCBox r) (certDThresh r)
        u.strings F).mpr ⟨B, hnode.2.1 B hbad, hB_eval⟩ hvpc
    · have hcatch_t : catchBool nOf g r ρ_prev t u.strings = true := by
        rw [catchBool_eq_true_iff]; intro σ hσ; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hσ
        obtain ⟨τ', hpref', hsum'⟩ :=
          (validPlayClosed_iff.mp hvpc).2.1 ts.length (by omega) i (by omega)
        refine ⟨τ', hpref', Rat.cast_le (K := ℝ).mp ?_⟩
        rw [sumUpTo_eq_sum]; push_cast
        have hF_eq : ∀ j : Fin (r + 1), F (ts.length, j.1, τ') =
            (scaleRat nOf j.1 : ℝ) * (g j.1 t (ρ_prev ++ τ') : ℝ) := fun j ↦ by
          simp [F, evalFAtReal, evalFAtRat, j.isLt]
        simpa [hF_eq] using hsum'
      have hcan : canStepAt nOf g r ρ_prev ts u t = true := by
        simp only [canStepAt, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
        exact ⟨⟨le_max_right _ _, hcatch_t⟩, br, hbr_mem,
          (evalBoxAt_eq_true_iff _ _ _ _ _ _ _).mpr hB_eval⟩
      exact stepTrace_ne_none_of_canStepAt (le_max_right _ _) hcan (hhalt s (le_max_left _ _))
  have hc1 : ∀ j : Fin (r + 1),
      List.ofFn (fun i : Fin u.strings.length ↦ fun τ' ↦ F (i.1, j.1, τ')) ∈ 𝓜 (lvlOf r) j.1 := by
    intro j; let ts' := ts ++ [t]
    have hpw' : ts'.Pairwise (· < ·) := List.pairwise_append.mpr
      ⟨hinv.ts_pw, List.pairwise_singleton _ _,
        fun x hx y hy ↦ (List.mem_singleton.mp hy) ▸ hts_lt x hx⟩
    have hlt' : ∀ x ∈ ts', x < t + 1 := fun x hx ↦ (List.mem_append.mp hx).elim
      (fun h ↦ (hts_lt x h).trans (Nat.lt_succ_self t))
      fun h ↦ (List.mem_singleton.mp h) ▸ Nat.lt_succ_self t
    have hmem_sc := (hScale (lvlOf r) j.1).const_mul ((hHom (lvlOf r) j.1).shift
      ((hSub (lvlOf r) j.1).mem_of_sublist (by simp [ts'])
        (list_map_sublist_ofFn (fun k σ ↦ (g j.1 k σ : ℝ)) hpw' hlt') (hmem r j t)) ρ_prev)
      (Rat.cast_pos.mpr (scaleRat_pos nOf j.1))
    rwa [show List.ofFn (fun i : Fin u.strings.length ↦ fun τ' ↦ F (i.1, j.1, τ')) =
        ((ts'.map (fun k σ ↦ (g j.1 k σ : ℝ))).map (fun M σ ↦ M (ρ_prev ++ σ))).map
          (fun M σ ↦ (scaleRat nOf j.1 : ℝ) * M σ) from by
      refine List.ext_getElem (by simp [ts', hlen_eq]) fun i hi₁ _ ↦ ?_
      simp only [List.getElem_ofFn, List.getElem_map, F, evalFAtReal, evalFAtRat, j.isLt,
        ↓reduceIte]
      funext τ'; have hi_len : i < ts.length + 1 := by simpa [hlen_eq] using hi₁
      have hget : ts[i]?.getD t = ts'[i]'(by simp [ts', hi_len]) := by
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi_len) with hlt | heq
        · simp [ts', hlt, List.getElem_append_left]
        · simp [ts', heq]
      rw [hget]; push_cast; rfl]
  have hc3 : ∀ r' < u.strings.length, ∑ j : Fin (r + 1), F (r', j.1, []) ≤ (certCBox r : ℝ) := by
    intro r' _
    have hF_eq : ∀ j : Fin (r + 1), F (r', j.1, []) =
        ((scaleRat nOf j.1 * g j.1 (ts[r']?.getD t) ρ_prev : ℚ) : ℝ) := fun j ↦ by
      simp [F, evalFAtReal, evalFAtRat, j.isLt]
    simp_rw [hF_eq, ← Rat.cast_sum, Rat.cast_le]; exact hroot (ts[r']?.getD t)
  rw [validPlayClosed_iff] at hnot_vpc
  simp only [not_and_or, not_forall, not_exists, not_le] at hnot_vpc
  rcases hnot_vpc with hnot1 | hnot2 | hnot3
  · exact absurd hc1 (fun h ↦ let ⟨_, j, hj⟩ := hnot1; hj (h j))
  · obtain ⟨r', hr', i, hi, hlt⟩ := hnot2
    have hlt_q : ∀ τ' : List Bool, τ' <+: u.strings[i]'(Nat.lt_of_le_of_lt hi hr') →
        ∑ j : Fin (r + 1), scaleRat nOf j.1 * g j.1 (ts[r']?.getD t) (ρ_prev ++ τ') <
          certDThresh r := by
      intro τ' hpref'
      have hF_eq : ∀ j : Fin (r + 1), F (r', j.1, τ') =
          ((scaleRat nOf j.1 * g j.1 (ts[r']?.getD t) (ρ_prev ++ τ') : ℚ) : ℝ) := fun j ↦ by
        simp [F, evalFAtReal, evalFAtRat, j.isLt]
      rcases hlt τ' with hnotp | hrl
      · exact absurd hpref' hnotp
      · simp_rw [hF_eq, ← Rat.cast_sum, Rat.cast_lt] at hrl; exact hrl
    have hr'_eq : r' = ts.length := by
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (hlen_eq ▸ hr')) with hr'_lt | hr'_eq
      · obtain ⟨τ', hpref', hsum'⟩ := hinv.past_catch r' hr'_lt i hi
        have hlt_q' := hlt_q τ' hpref'
        rw [List.getElem?_eq_getElem hr'_lt, Option.getD_some, ← sumUpTo_eq_sum] at hlt_q'
        exact absurd hlt_q' (not_lt.mpr hsum')
      · exact hr'_eq
    have hi_eq : i = ts.length := by
      subst hr'_eq; rcases Nat.lt_or_eq_of_le hi with hi_lt | hi_eq
      · obtain ⟨τ', hpref', hsum'⟩ := hinv.past_catch i hi_lt i le_rfl
        have hmono_sum :
            sumUpTo nOf g r ts[i] (ρ_prev ++ τ') ≤ sumUpTo nOf g r t (ρ_prev ++ τ') := by
          rw [sumUpTo_eq_sum, sumUpTo_eq_sum]
          exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            (hmono j.1 (ρ_prev ++ τ') (hts_lt _ (List.getElem_mem hi_lt)).le)
            (scaleRat_pos nOf j.1).le
        have hbad := hlt_q τ' hpref'
        rw [show ts[ts.length]?.getD t = t by simp, ← sumUpTo_eq_sum] at hbad
        exact absurd hbad (not_lt.mpr (hsum'.trans hmono_sum))
      · exact hi_eq
    have hlast_eq : u.strings.getLast hne = u.strings[i]'(Nat.lt_of_le_of_lt hi hr') := by
      rw [List.getLast_eq_getElem]; congr 1; omega
    have ht_lt := hlt_q τ (hlast_eq ▸ hτ)
    rw [show ts[r']?.getD t = t by rw [hr'_eq]; simp, ← sumUpTo_eq_sum] at ht_lt
    have hnd_g : ∀ j : Fin (r + 1), g j.1 t₀ (ρ_prev ++ τ) ≤ g j.1 t (ρ_prev ++ τ) := fun j ↦ by
      have hlist :=
        isNondecreasingList_iff.mp ((hnd (lvlOf r) j.1).isNondecreasingList (hmem r j t))
      have hle := hlist t₀ t (le_max_left t₀ _)
        (List.length_ofFn ▸ Nat.lt_succ_of_le (le_max_left t₀ _)) (by simp) (ρ_prev ++ τ)
      simp only [List.getElem_ofFn] at hle
      exact Rat.cast_le (K := ℝ).mp hle
    have hmono_t₀ : sumUpTo nOf g r t₀ (ρ_prev ++ τ) ≤ sumUpTo nOf g r t (ρ_prev ++ τ) := by
      rw [sumUpTo_eq_sum, sumUpTo_eq_sum]
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hnd_g j)
        (scaleRat_pos nOf j.1).le
    exact hmono_t₀.trans_lt ht_lt
  · obtain ⟨r', hr', hlt⟩ := hnot3; exact absurd (hc3 r' hr') (not_le.mpr hlt)

private lemma ennreal_mul_two_inv_pow_le_of_rat {k n m : ℕ}
    (h : (k : ℚ) * (2 : ℚ)⁻¹ ^ n ≤ (2 : ℚ)⁻¹ ^ m) :
    (k : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ n ≤ (2 : ℝ≥0∞)⁻¹ ^ m := by
  have hq : ((k * 2 ^ m : ℕ) : ℚ) ≤ ((2 ^ n : ℕ) : ℚ) := by
    have hmul := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ n * (2 : ℚ) ^ m)
    push_cast
    have h1 : (k : ℚ) * (2 : ℚ)⁻¹ ^ n * ((2 : ℚ) ^ n * (2 : ℚ) ^ m) = (k : ℚ) * (2 : ℚ) ^ m := by
      rw [inv_pow]; field_simp
    have h2 : (2 : ℚ)⁻¹ ^ m * ((2 : ℚ) ^ n * (2 : ℚ) ^ m) = (2 : ℚ) ^ n := by
      rw [inv_pow]; field_simp
    linarith
  have hm0 : (2 : ℝ≥0∞) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
  have hmtop : (2 : ℝ≥0∞) ^ m ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have hn0 : (2 : ℝ≥0∞) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have hntop : (2 : ℝ≥0∞) ^ n ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  rw [← ENNReal.mul_le_mul_iff_left (mul_ne_zero hm0 hn0) (ENNReal.mul_ne_top hmtop hntop)]
  have hlhs : ((k : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ n) * ((2 : ℝ≥0∞) ^ m * (2 : ℝ≥0∞) ^ n) =
      ((k * 2 ^ m : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.inv_pow, mul_comm ((2 : ℝ≥0∞) ^ m), ← mul_assoc, mul_assoc (k : ℝ≥0∞),
      ENNReal.inv_mul_cancel hn0 hntop, mul_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hrhs : (2 : ℝ≥0∞)⁻¹ ^ m * ((2 : ℝ≥0∞) ^ m * (2 : ℝ≥0∞) ^ n) = ((2 ^ n : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.inv_pow, ← mul_assoc, ENNReal.inv_mul_cancel hm0 hmtop, one_mul, Nat.cast_pow,
      Nat.cast_ofNat]
  rw [hlhs, hrhs, Nat.cast_le]; exact Nat.cast_le.mp hq

private lemma drop_prefix_of_prefix_append {α : Type*} {p a b : List α}
    (hp : p <+: a ++ b) (hlen : a.length ≤ p.length) :
    p.drop a.length <+: b ∧ p = a ++ p.drop a.length := by
  have htake : p.take a.length = a := by
    obtain ⟨u, hu⟩ := hp; have h1 := congr_arg (List.take a.length) hu
    rw [List.take_append_of_le_length hlen, List.take_left] at h1; exact h1
  have hp_eq : p = a ++ p.drop a.length := by
    conv_lhs => rw [← List.take_append_drop a.length p, htake]
  refine ⟨?_, hp_eq⟩; rw [hp_eq] at hp; exact (List.prefix_append_right_inj a).mp hp

/-- **Effective Martin-Löf test construction**: from computable stage supermartingale rational
approximations `g m s σ` whose levelwise finite horizons lie in `𝓜 (lvlOf r) j` and win the
class catching game at every target `< 1`, constructs a non-Martin-Löf-random sequence
`X : ℕ → Bool` on which no limit of `g m s` succeeds. -/
theorem exists_nonRandom_not_succeedsOn_of_stageRat
    {lvlOf : ℕ → ℕ} (hlvl : Computable lvlOf)
    {g : ℕ → ℕ → List Bool → ℚ}
    (hg : Computable (fun p : (ℕ × ℕ) × List Bool ↦ g p.1.1 p.1.2 p.2))
    (hmono : ∀ m σ, Monotone (fun s ↦ g m s σ))
    (hnil : ∀ m s, g m s [] ≤ 1)
    {𝓜 : ℕ → ℕ → Set (List (List Bool → ℝ))}
    (hsm : ∀ lvl j, IsSupermartingaleClass (𝓜 lvl j))
    (hnd : ∀ lvl j, IsNondecreasingClass (𝓜 lvl j))
    (hHom : ∀ lvl j, IsHomogeneousClass (𝓜 lvl j))
    (hScale : ∀ lvl j, IsScaleClosedClass (𝓜 lvl j))
    (hSub : ∀ lvl j, IsSubsequenceClosedClass (𝓜 lvl j))
    (hmem : ∀ r (j : Fin (r + 1)) (s : ℕ),
      List.ofFn (fun i : Fin (s + 1) ↦ fun σ ↦ (g j.1 i.1 σ : ℝ)) ∈ 𝓜 (lvlOf r) j.1)
    {R : ℕ × ℕ × ℕ × RatBox (ℕ × List Bool) → Prop} (hR : REPred R)
    (hR_spec : ∀ r (j : Fin (r + 1)) (t : ℕ) (L : List (List Bool → ℝ)), L.length = t + 1 →
      (L ∉ 𝓜 (lvlOf r) j.1 ↔
        ∃ B : RatBox (ℕ × List Bool), R (lvlOf r, j.1, t, B) ∧ evalRatBox (approxAt L) B))
    (hwin : ∀ r (c ε : ℚ), c < 1 → 0 < ε →
      ∃ n : ℕ, ClassCatchWins (fun j : Fin (r + 1) ↦ 𝓜 (lvlOf r) j.1) (c : ℝ) 1 n (ε : ℝ)) :
    ∃ X : ℕ → Bool, ¬ IsMartinLofRandom X ∧
      ∀ (m : ℕ) (M : List Bool → ℝ),
        (∀ σ : List Bool, Filter.Tendsto (fun s ↦ (g m s σ : ℝ)) Filter.atTop (nhds (M σ))) →
        ¬ SucceedsOn M X := by
  classical
  have hex : ∀ r : ℕ, ∃ n cert, 1 ≤ n ∧
      ValidWinCert R (lvlOf r) (r + 1) (certCBox r) (certDThresh r) n (certEps r) cert := fun r ↦ by
    obtain ⟨n₀, hw₀⟩ := hwin r (certCTarget r) (certEps r) (certCTarget_lt_one r) (certEps_pos r)
    have hw1 := classCatchWins_mono_length (fun j ↦ hsm (lvlOf r) j.1)
      (fun j ↦ hSub (lvlOf r) j.1) (le_max_left n₀ 1) hw₀
    have hw2 := classCatchWins_scale (fun j ↦ hScale (lvlOf r) j.1)
      (Rat.cast_pos.mpr (certDThresh_pos r)) hw1
    rw [one_mul, ← Rat.cast_mul] at hw2
    obtain ⟨cert, hcert⟩ := exists_winCert_of_classCatchWins (hR_spec r)
      (Rat.cast_lt.mpr (certCBox_lt_certCTarget_mul_certDThresh r)) le_rfl hw2
    exact ⟨max n₀ 1, cert, le_max_right n₀ 1, hcert⟩
  obtain ⟨nOf, certOf, hnOf, hcertOf, hvalid⟩ :=
    exists_computable_cert_of_rePred hR Primrec.succ.to_comp hlvl hex
  have hpos : ∀ r, 1 ≤ nOf r := fun r ↦ (hvalid r).1
  have hcert : ∀ r, ValidWinCert R (lvlOf r) (r + 1) (certCBox r) (certDThresh r)
      (nOf r) (certEps r) (certOf r) := fun r ↦ (hvalid r).2
  have hsm_g : ∀ (r : ℕ) (j : Fin (r + 1)) (t : ℕ),
      IsSupermartingale (fun σ ↦ (g j.1 t σ : ℝ)) := fun r j t ↦
    (hsm (lvlOf r) j.1).isSupermartingale (hmem r j t) (List.mem_ofFn.mpr ⟨Fin.last t, rfl⟩)
  let V_set (r : ℕ) : Set (ℕ → Bool) :=
    ⋃ (σ : List Bool) (_ : ∃ s : ℕ, σ = activePath nOf g certOf r s), PiNat.wordCylinder σ
  have hV_ce : IsUniformCEOpenSeq V_set := isUniformCEOpenSeq_iff.mpr
    ⟨fun p : ℕ × List Bool ↦ ∃ s : ℕ, p.2 = activePath nOf g certOf p.1 s,
      rePred_exists (computablePred_eq (Computable.snd.comp Computable.fst)
        ((computable₂_activePath hnOf hg hcertOf).comp
          (Computable.fst.comp Computable.fst) Computable.snd)).to_re, fun _ ↦ rfl⟩
  have hactiveWord_len : ∀ r ρ_prev s,
      (activeWord nOf g certOf r ρ_prev s).length = ρ_prev.length + nOf r := fun r ρ_prev s ↦ by
    have hinv := traceStep_inv (g := g) ρ_prev s (hcert r) (2 ^ nOf r)
    have hne : (traceCertLevel nOf g certOf r ρ_prev s).1.strings ≠ [] :=
      List.ne_nil_of_length_pos (by dsimp only [traceCertLevel]; rw [hinv.len_eq]; omega)
    rw [activeWord, List.length_append, last_reverse_getD_eq hne,
      hinv.str_len _ (List.getLast_mem hne)]
  have hactivePath_len : ∀ r s, (activePath nOf g certOf r s).length = cumLen nOf (r + 1) := by
    intro r s; induction r with
    | zero => simp [activePath, hactiveWord_len, cumLen]
    | succ r ih => simp [activePath, hactiveWord_len, ih, cumLen]
  have hV_meas : ∀ r : ℕ, fairCoinMeasure (V_set r) ≤ (2 : ℝ≥0∞)⁻¹ ^ r := by
    intro r
    let parentPath (s : ℕ) : List Bool :=
      match r with | 0 => [] | r' + 1 => activePath nOf g certOf r' s
    have hparent_len : ∀ s, (parentPath s).length = cumLen nOf r := fun s ↦ by
      cases r with | zero => rfl | succ r' => exact hactivePath_len r' s
    let emitAt (ρ : List Bool) : Finset (List Bool) := (stringsOfLength (nOf r)).filter fun τ ↦
      ∃ s : ℕ, τ = (traceCertLevel nOf g certOf r ρ s).1.strings.reverse[0]?.getD []
    have hV_sub : V_set r ⊆ ⋃ ρ ∈ stringsOfLength (cumLen nOf r),
        ⋃ τ ∈ emitAt ρ, PiNat.wordCylinder (ρ ++ τ) := by
      intro Y hY; rcases Set.mem_iUnion₂.mp hY with ⟨σ, ⟨s, rfl⟩, hYσ⟩
      let ρ := parentPath s; have hinv := traceStep_inv (g := g) ρ s (hcert r) (2 ^ nOf r)
      have hne : (traceCertLevel nOf g certOf r ρ s).1.strings ≠ [] :=
        List.ne_nil_of_length_pos (by dsimp only [traceCertLevel]; rw [hinv.len_eq]; omega)
      let τ := (traceCertLevel nOf g certOf r ρ s).1.strings.reverse[0]?.getD []
      have hτ_len : τ.length = nOf r := by
        dsimp only [τ]; rw [last_reverse_getD_eq hne]; exact hinv.str_len _ (List.getLast_mem hne)
      have hact_eq : activePath nOf g certOf r s = ρ ++ τ := by cases r <;> rfl
      exact Set.mem_iUnion₂.mpr ⟨ρ, mem_stringsOfLength.mpr (hparent_len s),
        Set.mem_iUnion₂.mpr ⟨τ, Finset.mem_filter.mpr ⟨mem_stringsOfLength.mpr hτ_len, s, rfl⟩,
          hact_eq ▸ hYσ⟩⟩
    have hemit_bound : ∀ ρ : List Bool,
        ((emitAt ρ).card : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ nOf r ≤ (2 : ℝ≥0∞)⁻¹ ^ (r + 2) := fun ρ ↦ by
      let sOf (τ : List Bool) : ℕ :=
        if h : ∃ s : ℕ, τ = (traceCertLevel nOf g certOf r ρ s).1.strings.reverse[0]?.getD []
        then Classical.choose h else 0
      let sMax := (emitAt ρ).sup sOf
      have hsub_fin : emitAt ρ ⊆ (traceCertLevel nOf g certOf r ρ sMax).1.strings.toFinset := by
        intro τ hτ; have hexτ := (Finset.mem_filter.mp hτ).2; let sτ := sOf τ
        have hsτ_eq : τ = (traceCertLevel nOf g certOf r ρ sτ).1.strings.reverse[0]?.getD [] := by
          dsimp only [sτ, sOf]; rw [dite_eq_left hexτ]; exact Classical.choose_spec hexτ
        have hinv_τ := traceStep_inv (g := g) ρ sτ (hcert r) (2 ^ nOf r)
        have hne_τ : (traceCertLevel nOf g certOf r ρ sτ).1.strings ≠ [] :=
          List.ne_nil_of_length_pos (by dsimp only [traceCertLevel]; rw [hinv_τ.len_eq]; omega)
        have hmem_τ : τ ∈ (traceCertLevel nOf g certOf r ρ sτ).1.strings := by
          rw [hsτ_eq, last_reverse_getD_eq hne_τ]; exact List.getLast_mem hne_τ
        exact List.mem_toFinset.mpr
          ((traceCertLevel_mono ρ (Finset.le_sup (f := sOf) hτ) (hcert r)).1.subset hmem_τ)
      have hinv_m := traceStep_inv (g := g) ρ sMax (hcert r) (2 ^ nOf r)
      have h1 :
          (emitAt ρ).card ≤ (traceCertLevel nOf g certOf r ρ sMax).1.strings.dedup.length := by
        dsimp only [traceCertLevel]
        rw [hinv_m.nodup.dedup, ← List.toFinset_card_of_nodup hinv_m.nodup]
        exact Finset.card_le_card hsub_fin
      exact ennreal_mul_two_inv_pow_le_of_rat (by
        simpa [certEps_def] using (mul_le_mul_of_nonneg_right
          (Rat.cast_le (K := ℚ).mpr (Nat.cast_le.mpr h1))
          (by positivity : (0 : ℚ) ≤ (2 : ℚ)⁻¹ ^ nOf r)).trans hinv_m.cost_le)
    calc fairCoinMeasure (V_set r)
        ≤ ∑ ρ ∈ stringsOfLength (cumLen nOf r), ∑ τ ∈ emitAt ρ,
            fairCoinMeasure (PiNat.wordCylinder (ρ ++ τ)) :=
          (MeasureTheory.measure_mono hV_sub).trans <|
            (MeasureTheory.measure_biUnion_finset_le _ _).trans
              (Finset.sum_le_sum fun ρ _ ↦ MeasureTheory.measure_biUnion_finset_le _ _)
      _ = ∑ ρ ∈ stringsOfLength (cumLen nOf r),
            (2 : ℝ≥0∞)⁻¹ ^ cumLen nOf r * (((emitAt ρ).card : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ nOf r) := by
          refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
          have hsum : ∑ τ ∈ emitAt ρ, fairCoinMeasure (PiNat.wordCylinder (ρ ++ τ)) =
              ∑ _τ ∈ emitAt ρ, (2 : ℝ≥0∞)⁻¹ ^ (cumLen nOf r + nOf r) :=
            Finset.sum_congr rfl fun τ hτ ↦ by
              simp [fairCoinMeasure_wordCylinder, mem_stringsOfLength.mp hρ,
                mem_stringsOfLength.mp (Finset.mem_filter.mp hτ).1]
          rw [hsum, Finset.sum_const, nsmul_eq_mul, pow_add]; ring
      _ ≤ ∑ _ρ ∈ stringsOfLength (cumLen nOf r),
            (2 : ℝ≥0∞)⁻¹ ^ cumLen nOf r * (2 : ℝ≥0∞)⁻¹ ^ (r + 2) :=
          Finset.sum_le_sum fun ρ _ ↦ mul_le_mul_of_nonneg_left (hemit_bound ρ) (by positivity)
      _ = (2 : ℝ≥0∞)⁻¹ ^ (r + 2) := by
          rw [Finset.sum_const, card_stringsOfLength, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
            ← mul_assoc, ← ENNReal.inv_pow, mul_comm ((2 : ℝ≥0∞) ^ cumLen nOf r),
            ENNReal.inv_mul_cancel (pow_ne_zero _ two_ne_zero)
              (ENNReal.pow_ne_top ENNReal.ofNat_ne_top), one_mul]
      _ ≤ (2 : ℝ≥0∞)⁻¹ ^ r := pow_le_pow_right_of_le_one' (by norm_num) (by omega)
  let S_at (r : ℕ) (ρ_prev : List Bool) : ℕ :=
    Classical.choose (traceCertLevel_stabilizes (g := g) ρ_prev (hcert r))
  have hS_at : ∀ r ρ_prev s, S_at r ρ_prev ≤ s → traceCertLevel nOf g certOf r ρ_prev s =
      traceCertLevel nOf g certOf r ρ_prev (S_at r ρ_prev) := fun r ρ_prev s hs ↦
    Classical.choose_spec (traceCertLevel_stabilizes (g := g) ρ_prev (hcert r)) s hs
  let stabWord : ℕ → List Bool := Nat.rec (activeWord nOf g certOf 0 [] (S_at 0 []))
    fun r prev ↦ activeWord nOf g certOf (r + 1) prev (S_at (r + 1) prev)
  let stabPrev : ℕ → List Bool | 0 => [] | r + 1 => stabWord r
  have hstabWord_eq : ∀ r,
      stabWord r = activeWord nOf g certOf r (stabPrev r) (S_at r (stabPrev r)) := fun r ↦ by
    cases r <;> rfl
  have hstabWord_len : ∀ r, (stabWord r).length = cumLen nOf (r + 1) := fun r ↦ by
    induction r with
    | zero => simp [stabWord, hactiveWord_len, cumLen]
    | succ r ih => simp [stabWord, hactiveWord_len, ih, cumLen]
  have hstabPrev_len : ∀ r, (stabPrev r).length = cumLen nOf r := fun r ↦ by
    cases r with | zero => rfl | succ r => exact hstabWord_len r
  have hstab_pref : ∀ {r₁ r₂}, r₁ ≤ r₂ → stabWord r₁ <+: stabWord r₂ := fun hle ↦ by
    induction hle with
    | refl => exact List.prefix_refl _
    | @step m _ ih => exact ih.trans (List.prefix_append (stabWord m) _)
  let S_cum : ℕ → ℕ := Nat.rec (S_at 0 []) fun r prev ↦ max prev (S_at (r + 1) (stabWord r))
  have hactive_stab : ∀ r s, S_cum r ≤ s → activePath nOf g certOf r s = stabWord r := by
    intro r; induction r with
    | zero => intro s hs; rw [activePath, activeWord, hS_at 0 [] s hs]; rfl
    | succ r ih =>
      intro s hs; rw [activePath, ih s ((le_max_left _ _).trans hs), activeWord,
        hS_at (r + 1) (stabWord r) s ((le_max_right _ _).trans hs)]; rfl
  let X : ℕ → Bool := fun i ↦ (stabWord i)[i]'(by
    have := le_cumLen_of_pos hpos (i + 1); rw [hstabWord_len]; omega)
  have hprefX : ∀ r : ℕ, prefixWord X (cumLen nOf (r + 1)) = stabWord r := by
    intro r; refine List.ext_getElem (by simp [hstabWord_len]) fun i hi₁ hi₂ ↦ ?_
    rw [getElem_prefixWord]; dsimp only [X]
    rcases le_total i r with hir | hri
    · have hi_lt : i < (stabWord i).length := by
        rw [hstabWord_len]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (le_cumLen_of_pos hpos _)
      exact (hstab_pref hir).getElem hi_lt
    · exact ((hstab_pref hri).getElem hi₂).symm
  have hX_not_mlr : ¬ IsMartinLofRandom X := by
    rw [not_isMartinLofRandom_iff]
    refine ⟨V_set, isMartinLofTest_iff.mpr ⟨hV_ce, hV_meas⟩, Set.mem_iInter.mpr fun r ↦ ?_⟩
    refine Set.mem_iUnion₂.mpr ⟨stabWord r, ⟨S_cum r, (hactive_stab r (S_cum r) le_rfl).symm⟩, ?_⟩
    rw [mem_wordCylinder_iff_prefixWord, hstabWord_len, hprefX r]
  have hcatch_of_root : ∀ (r : ℕ),
      (∀ t' : ℕ, ∑ j : Fin (r + 1), scaleRat nOf j.1 * g j.1 t' (stabPrev r) ≤ certCBox r) →
      ∀ (t' : ℕ) (τ : List Bool),
        τ <+: (traceCertLevel nOf g certOf r (stabPrev r)
          (S_at r (stabPrev r))).1.strings.reverse[0]?.getD [] →
        sumUpTo nOf g r t' (stabPrev r ++ τ) < certDThresh r := by
    intro r hroot t' τ hτ
    let st := traceCertLevel nOf g certOf r (stabPrev r) (S_at r (stabPrev r))
    have hinv := traceStep_inv (g := g) (stabPrev r) (S_at r (stabPrev r)) (hcert r) (2 ^ nOf r)
    have hne : st.1.strings ≠ [] :=
      List.ne_nil_of_length_pos (by dsimp only [st, traceCertLevel]; rw [hinv.len_eq]; omega)
    have hhalt : ∀ s ≥ S_at r (stabPrev r),
        stepTrace nOf g (certOf r) r (stabPrev r) s st = none := fun s hs ↦ by
      dsimp only [st]; rw [← hS_at r (stabPrev r) s hs]
      exact traceCertLevel_halted (stabPrev r) s (hcert r)
    rw [last_reverse_getD_eq hne] at hτ
    exact not_catch_of_halted hmono hnd hHom hScale hSub hmem hR_spec (hcert r)
      (hsm_g r) hroot hinv hhalt hne t' τ hτ
  have hstage_bounds : ∀ r : ℕ,
      (∀ t' : ℕ, ∑ j : Fin (r + 1), scaleRat nOf j.1 * g j.1 t' (stabPrev r) ≤ certCBox r) ∧
      (∀ (t' : ℕ) (τ : List Bool),
        τ <+: (traceCertLevel nOf g certOf r (stabPrev r)
          (S_at r (stabPrev r))).1.strings.reverse[0]?.getD [] →
        sumUpTo nOf g r t' (stabPrev r ++ τ) < certDThresh r) := by
    intro r; induction r with
    | zero =>
      have hroot0 : ∀ t' : ℕ,
          ∑ j : Fin 1, scaleRat nOf j.1 * g j.1 t' (stabPrev 0) ≤ certCBox 0 := fun t' ↦ by
        simp only [Fin.sum_univ_one, Fin.val_zero, stabPrev]
        rw [show scaleRat nOf 0 = (1 / 16 : ℚ) by simp [scaleRat, cumLen]; norm_num,
          show certCBox 0 = (5 / 4 : ℚ) by simp [certCBox]; norm_num]
        nlinarith [hnil 0 t']
      exact ⟨hroot0, hcatch_of_root 0 hroot0⟩
    | succ r ih =>
      have hroot_succ : ∀ t' : ℕ, ∑ j : Fin (r + 2),
          scaleRat nOf j.1 * g j.1 t' (stabPrev (r + 1)) ≤ certCBox (r + 1) := by
        intro t'; rw [Fin.sum_univ_castSucc]
        have hprev_sum := ih.2 t' _ (List.prefix_refl _)
        have hstab_eq : stabPrev r ++ (traceCertLevel nOf g certOf r (stabPrev r)
            (S_at r (stabPrev r))).1.strings.reverse[0]?.getD [] = stabPrev (r + 1) := by
          dsimp only [stabPrev]; rw [hstabWord_eq r, activeWord]
        rw [hstab_eq, sumUpTo_eq_sum] at hprev_sum
        have hg_real : (scaleRat nOf (r + 1) : ℝ) * (g (r + 1) t' (stabPrev (r + 1)) : ℝ) ≤
            (2 : ℝ)⁻¹ ^ (r + 5) := by
          have h1 : (g (r + 1) t' (stabPrev (r + 1)) : ℝ) ≤ (2 : ℝ) ^ cumLen nOf (r + 1) := by
            have hle :=
              (hsm_g (r + 1) (Fin.last (r + 1)) t').le_two_pow_mul_nil (stabPrev (r + 1))
            rw [hstabPrev_len (r + 1)] at hle
            exact hle.trans (mul_le_of_le_one_right (by positivity)
              (by exact_mod_cast hnil (r + 1) t'))
          calc (scaleRat nOf (r + 1) : ℝ) * (g (r + 1) t' (stabPrev (r + 1)) : ℝ)
              ≤ (scaleRat nOf (r + 1) : ℝ) * (2 : ℝ) ^ cumLen nOf (r + 1) :=
                mul_le_mul_of_nonneg_left h1 (Rat.cast_nonneg.mpr (scaleRat_pos nOf (r + 1)).le)
            _ = (2 : ℝ)⁻¹ ^ (r + 5) := by
                rw [scaleRat, Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat,
                  show cumLen nOf (r + 1) + (r + 1) + 4 = cumLen nOf (r + 1) + (r + 5) by omega,
                  pow_add]
                have h2 : (2 : ℝ)⁻¹ ^ cumLen nOf (r + 1) * (2 : ℝ) ^ cumLen nOf (r + 1) = 1 := by
                  rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
                linear_combination ((2 : ℝ)⁻¹ ^ (r + 5)) * h2
        have hg_q5 :
            scaleRat nOf (r + 1) * g (r + 1) t' (stabPrev (r + 1)) ≤ (2 : ℚ)⁻¹ ^ (r + 5) :=
          Rat.cast_le (K := ℝ).mp (by push_cast; exact hg_real)
        have hg_q :
            scaleRat nOf (r + 1) * g (r + 1) t' (stabPrev (r + 1)) ≤ (2 : ℚ)⁻¹ ^ (r + 3) :=
          hg_q5.trans (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega))
        have hgap := certCBox_succ_sub_certDThresh r
        dsimp only [Fin.val_castSucc, Fin.val_last]; linarith [hprev_sum.le]
      exact ⟨hroot_succ, hcatch_of_root (r + 1) hroot_succ⟩
  have hterm_bound : ∀ (m t L : ℕ), (scaleRat nOf m : ℝ) * (g m t (prefixWord X L) : ℝ) ≤ 2 := by
    intro m t L; obtain ⟨r, hlo, hhi⟩ := exists_cumLen_interval hpos L
    rcases le_or_gt m r with hmr | hrm
    · have hpref_r : prefixWord X L <+: stabWord r := by
        rw [← hprefX r, List.prefix_iff_eq_take, length_prefixWord, take_prefixWord X hhi]
      have hlen_r : (stabPrev r).length ≤ (prefixWord X L).length := by
        rw [hstabPrev_len, length_prefixWord]; exact hlo
      rw [hstabWord_eq r, activeWord] at hpref_r
      obtain ⟨hτ_pref, hτ_eq⟩ := drop_prefix_of_prefix_append hpref_r hlen_r
      have hsum_lt := (hstage_bounds r).2 t _ hτ_pref; rw [← hτ_eq, sumUpTo_eq_sum] at hsum_lt
      have hle_sum : (scaleRat nOf m : ℝ) * (g m t (prefixWord X L) : ℝ) ≤
          ((∑ j : Fin (r + 1), scaleRat nOf j.1 * g j.1 t (prefixWord X L) : ℚ) : ℝ) := by
        push_cast; exact Finset.single_le_sum (fun j _ ↦ mul_nonneg
          (Rat.cast_nonneg.mpr (scaleRat_pos nOf j.1).le) ((hsm_g r j t).nonneg _))
          (Finset.mem_univ (⟨m, Nat.lt_succ_of_le hmr⟩ : Fin (r + 1)))
      exact hle_sum.trans
        (le_of_lt ((Rat.cast_lt.mpr hsum_lt).trans (by exact_mod_cast certDThresh_lt_two r)))
    · have hgm := (hsm_g m (Fin.last m) t).le_two_pow_mul_nil (prefixWord X L)
      rw [length_prefixWord] at hgm
      have h1 : (g m t (prefixWord X L) : ℝ) ≤ (2 : ℝ) ^ cumLen nOf m := hgm.trans <|
        (mul_le_of_le_one_right (by positivity) (by exact_mod_cast hnil m t)).trans
          (pow_le_pow_right₀ (by norm_num) (hhi.trans (cumLen_le_of_le hrm)))
      calc (scaleRat nOf m : ℝ) * (g m t (prefixWord X L) : ℝ)
          ≤ (scaleRat nOf m : ℝ) * (2 : ℝ) ^ cumLen nOf m :=
            mul_le_mul_of_nonneg_left h1 (Rat.cast_nonneg.mpr (scaleRat_pos nOf m).le)
        _ = (2 : ℝ)⁻¹ ^ (m + 4) := by
            rw [scaleRat, Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat,
              show cumLen nOf m + m + 4 = cumLen nOf m + (m + 4) by omega, pow_add]
            have h2 : (2 : ℝ)⁻¹ ^ cumLen nOf m * (2 : ℝ) ^ cumLen nOf m = 1 := by
              rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
            linear_combination ((2 : ℝ)⁻¹ ^ (m + 4)) * h2
        _ ≤ 2 := by
            have : (2 : ℝ)⁻¹ ^ (m + 4) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num); linarith
  refine ⟨X, hX_not_mlr, fun m M htend hsucc ↦ ?_⟩
  have hsc_pos : (0 : ℝ) < (scaleRat nOf m : ℝ) := Rat.cast_pos.mpr (scaleRat_pos nOf m)
  obtain ⟨L, hL⟩ := succeedsOn_iff_forall_gt.mp hsucc (2 / (scaleRat nOf m : ℝ))
  have hle2 : (scaleRat nOf m : ℝ) * M (prefixWord X L) ≤ 2 := le_of_tendsto
    (tendsto_const_nhds.mul (htend (prefixWord X L)))
    (Filter.Eventually.of_forall fun t ↦ hterm_bound m t L)
  linarith [(div_lt_iff₀' hsc_pos).mp hL]

end Papers.arxiv_2112_14416
