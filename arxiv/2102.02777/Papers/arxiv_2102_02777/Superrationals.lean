module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralph L. Childress, "Recursive Prime
   Factorizations: Dyck Words as Numbers", arXiv:2102.02777 (v4),
   https://arxiv.org/abs/2102.02777. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02777.InflatabilityPoints
public import Papers.arxiv_2102_02777.QuasiminimalAutomata

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.List.TFAE
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.NumberTheory.Transcendental.GelfondSchneider.Gelfond.Theorem

/-!
# Superrational Numbers, Quasiminimal Languages, and Spelling Disproofs

Formalization of the non-Schanuel `v4` additions in Childress, *Recursive Prime Factorizations:
Dyck Words as Numbers* (`arXiv:2102.02777v4`), proved unconditionally under standard Lean axioms.
Inflatability points and Section 5.10 automata extensions are proved in and re-exported from
`Papers.«arxiv-2102.02777».InflatabilityPoints` and
`Papers.«arxiv-2102.02777».QuasiminimalAutomata`.

## Main declarations

* `Interpretation.minimalSpelling`, `Language.IsQuasiminimal`, `stdMinNatRPFLang_isQuasiminimal`,
  `isQuasiminimal_of_injOn`: inverse spelling notation for minimal interpretations and quasiminimal
  formal languages.
* `equiv_defs_rpfNMin`: three-way equivalence characterizing `𝒟_{r_min}`.
* `InductiveNatReal`, `InductivePosNatReal`, `InductiveSuperrational`, `superrational`,
  `SignedPrimePowerTower`, `transcendental_two_rpow_sqrt_two`, `irrational_two_rpow_sqrt_two`,
  `rpfRealEval_mem_superrational`, `rpfRealEval_sign`, `reduceToQuasiMin`,
  `rpfRealEval_image_stdQuasiMinRPFLang_eq_range`: algebraic construction of `ℕ`, `ℕ_+`, and the
  superrational numbers `𝕊`, transcendence of `2^√2` via Gelfond–Schneider, evaluation sign and
  quasiminimal reduction, and toggling/Gelfond–Schneider worked examples.
* `not_exists_prod_nthPrime_rpow_of_neg`, `not_exists_prod_nthPrime_zpow_eq_sqrt_two`,
  `not_exists_prod_nthPrime_zpow_eq_two_rpow_sqrt_two`: disproofs of the literal negative and
  integer-exponent clauses in `def:MostSignificantPrimeBase` and
  `def:Nonsurjective_Superrational_Spelling`.
-/

public section

namespace Papers.arxiv_2102_02777

universe u v

/-! ### Minimal inverse spelling notation and quasiminimal languages -/

/-- Inverse spelling function `g = f⁻¹ : S → L` associated to a minimal interpretation
`(L, S, f)`. -/
noncomputable def Interpretation.minimalSpelling {α : Type u} {S : Type v}
    (I : Interpretation α S) (hmin : I.IsMinimal) : S → { w : List α // w ∈ I.lang } :=
  Function.surjInv ((Interpretation.isMinimal_iff I).mp hmin).2

theorem Interpretation.minimalSpelling_def {α : Type u} {S : Type v}
    (I : Interpretation α S) (hmin : I.IsMinimal) :
    I.minimalSpelling hmin = Function.surjInv ((Interpretation.isMinimal_iff I).mp hmin).2 := by rfl

@[simp]
theorem Interpretation.eval_minimalSpelling {α : Type u} {S : Type v}
    (I : Interpretation α S) (hmin : I.IsMinimal) (s : S) :
    I.eval (I.minimalSpelling hmin s) = s :=
  Function.surjInv_eq ((Interpretation.isMinimal_iff I).mp hmin).2 s

@[simp]
theorem Interpretation.minimalSpelling_eval {α : Type u} {S : Type v}
    (I : Interpretation α S) (hmin : I.IsMinimal) (w : { w : List α // w ∈ I.lang }) :
    I.minimalSpelling hmin (I.eval w) = w :=
  ((Interpretation.isMinimal_iff I).mp hmin).1 (I.eval_minimalSpelling hmin (I.eval w))

/-- The inverse spelling function of a minimal interpretation is bijective. -/
theorem Interpretation.minimalSpelling_bijective {α : Type u} {S : Type v}
    (I : Interpretation α S) (hmin : I.IsMinimal) :
    Function.Bijective (I.minimalSpelling hmin) :=
  ⟨fun _ _ h ↦ by simpa using congrArg I.eval h,
   fun w ↦ ⟨I.eval w, I.minimalSpelling_eval hmin w⟩⟩

/-- On `stdMinimalNatInterp`, `minimalSpelling` recovers `rpfNatSpell`. -/
theorem stdMinimalNatInterp_minimalSpelling (n : ℕ) :
    (stdMinimalNatInterp.minimalSpelling stdMinimalNatInterp_isMinimal n : List DyckStep) =
      (rpfNatSpell n : List DyckStep) := by
  have hev := stdMinimalNatInterp.eval_minimalSpelling stdMinimalNatInterp_isMinimal n
  rw [stdMinimalNatInterp_eval_apply] at hev
  have h := congrArg rpfNatSpell hev
  rw [rpfNatSpell_rpfNatEvalMin] at h
  exact congrArg Subtype.val h

/-- On `stdMinimalRatInterp`, `minimalSpelling` recovers `rpfRatSpell`. -/
theorem stdMinimalRatInterp_minimalSpelling (q : ℚ) :
    (stdMinimalRatInterp.minimalSpelling stdMinimalRatInterp_isMinimal q : List DyckStep) =
      (rpfRatSpell q : List DyckStep) := by
  have hev := stdMinimalRatInterp.eval_minimalSpelling stdMinimalRatInterp_isMinimal q
  rw [stdMinimalRatInterp_eval_apply] at hev
  have h := congrArg rpfRatSpell hev
  rw [rpfRatSpell_rpfRatEvalMin] at h
  exact congrArg Subtype.val h

/-- A formal language `L` is quasiminimal when it underlies both a minimal interpretation and a
nonminimal interpretation. -/
def Language.IsQuasiminimal {α : Type u} (L : Language α) : Prop :=
  (∃ (S : Type u) (I₁ : Interpretation α S), I₁.lang = L ∧ I₁.IsMinimal) ∧
    (∃ (T : Type u) (I₂ : Interpretation α T), I₂.lang = L ∧ ¬ I₂.IsMinimal)

theorem isQuasiminimal_def {α : Type u} (L : Language α) :
    Language.IsQuasiminimal L =
      ((∃ (S : Type u) (I₁ : Interpretation α S), I₁.lang = L ∧ I₁.IsMinimal) ∧
        (∃ (T : Type u) (I₂ : Interpretation α T), I₂.lang = L ∧ ¬ I₂.IsMinimal)) := by rfl

@[simp]
theorem isQuasiminimal_iff {α : Type u} (L : Language α) :
    Language.IsQuasiminimal L ↔
      (∃ (S : Type u) (I₁ : Interpretation α S), I₁.lang = L ∧ I₁.IsMinimal) ∧
        (∃ (T : Type u) (I₂ : Interpretation α T), I₂.lang = L ∧ ¬ I₂.IsMinimal) := by rfl

/-- Criterion for `Language.IsQuasiminimal L` from an injective surjection onto `S` and a
non-injective surjection onto `T`. -/
theorem isQuasiminimal_of_injOn {α : Type u} {L : Language α} {S T : Type u}
    {f : List α → S} {g : List α → T}
    (hf_inj : Set.InjOn f L) (hf_surj : Set.SurjOn f L Set.univ)
    (hg_surj : Set.SurjOn g L Set.univ) (hg_not_inj : ¬ Set.InjOn g L) :
    Language.IsQuasiminimal L := by
  have hf_s : Function.Surjective (fun w : { w : List α // w ∈ L } ↦ f w.1) := fun s ↦ by
    obtain ⟨w, hw, rfl⟩ := hf_surj (Set.mem_univ s); exact ⟨⟨w, hw⟩, rfl⟩
  have hg_s : Function.Surjective (fun w : { w : List α // w ∈ L } ↦ g w.1) := fun t ↦ by
    obtain ⟨w, hw, rfl⟩ := hg_surj (Set.mem_univ t); exact ⟨⟨w, hw⟩, rfl⟩
  refine ⟨⟨S, ⟨L, fun w ↦ f w.1, hf_s⟩, rfl,
      (Interpretation.isMinimal_iff _).mpr ⟨fun a b hab ↦ Subtype.ext (hf_inj a.2 b.2 hab), hf_s⟩⟩,
    ⟨T, ⟨L, fun w ↦ g w.1, hg_s⟩, rfl, fun hmin ↦ hg_not_inj fun a ha b hb hab ↦
      congrArg Subtype.val (((Interpretation.isMinimal_iff _).mp hmin).1
        (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hab)⟩⟩

/-- `stdMinNatRPFLang` is quasiminimal: minimal on `ℕ` via `stdMinimalNatInterp` and nonminimal on
`Bool` via parity of `rpfNatEvalMin`. -/
theorem stdMinNatRPFLang_isQuasiminimal : Language.IsQuasiminimal stdMinNatRPFLang := by
  refine ⟨⟨ℕ, stdMinimalNatInterp, stdMinimalNatInterp_lang, stdMinimalNatInterp_isMinimal⟩,
    ⟨Bool, ⟨stdMinNatRPFLang, fun w ↦ (rpfNatEvalMin w) % 2 == 0, ?_⟩, rfl, ?_⟩⟩
  · intro b
    cases b with
    | false => exact ⟨rpfNatSpell 1, by simp⟩
    | true => exact ⟨rpfNatSpell 0, by simp⟩
  · intro hmin
    have heq : ((rpfNatEvalMin (rpfNatSpell 0)) % 2 == 0) =
        ((rpfNatEvalMin (rpfNatSpell 2)) % 2 == 0) := by simp
    have h02 := rpfNatSpell_injective (((Interpretation.isMinimal_iff _).mp hmin).1 heq)
    omega

/-! ### Three-way equivalence for `𝒟_{r_min}` -/

/-- Three-way characterization of `stdMinNatRPFLang` (`RPFs.tex`
`thm:EquivalentDefinitionsOfRPFNMin`): fixed points of `γ_{ℕ_r} ∘ α_{ℕ_r}`, membership in
`stdMinNatRPFLang`, and Dyck words avoiding `)())` and terminal `)()`. -/
theorem equiv_defs_rpfNMin (w : List DyckStep) :
    [ (∃ d : DyckWord, d.toList = w ∧ rpfNatSpellWord (rpfNatEval d) = d),
      w ∈ stdMinNatRPFLang,
      w ∈ dyckLanguage ∧ AvoidsMinNatPatterns w ].TFAE := by
  tfae_have 1 ↔ 2 := by
    refine ⟨fun ⟨d, hdw, hfix⟩ ↦ ?_, fun hw ↦ ?_⟩
    · exact hdw ▸ (eq_rpfNatSpellWord_rpfNatEval_iff_mem_stdMinNatRPFLang d).mp hfix.symm
    · obtain ⟨n, hn⟩ := (mem_stdMinNatRPFLang_iff w).mp hw
      exact ⟨rpfNatSpellWord n, hn, by rw [rpfNatEval_rpfNatSpellWord]⟩
  tfae_have 2 ↔ 3 := mem_stdMinNatRPFLang_iff_avoids w
  tfae_finish

/-! ### Algebraic construction of `ℕ`, `ℕ_+`, and the superrational numbers `𝕊` -/

/-- Algebraic inductive definition of the natural numbers inside `ℝ` as the closure of `{0}` under
prime-base exponentiation and multiplication (`RPFs.tex` `def:Natural`). -/
inductive InductiveNatReal : ℝ → Prop
  | zero : InductiveNatReal 0
  | prime_pow {p : ℕ} (hp : p.Prime) {x : ℝ} (hx : InductiveNatReal x) :
      InductiveNatReal ((p : ℝ) ^ x)
  | mul {x y : ℝ} (hx : InductiveNatReal x) (hy : InductiveNatReal y) :
      InductiveNatReal (x * y)

/-- `InductiveNatReal` generates precisely the nonnegative integers in `ℝ`. -/
theorem inductiveNatReal_iff (x : ℝ) : InductiveNatReal x ↔ ∃ n : ℕ, (n : ℝ) = x := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · induction hx with
    | zero => exact ⟨0, by simp⟩
    | prime_pow hp _ ih =>
      obtain ⟨n, rfl⟩ := ih
      exact ⟨_, by rw [Real.rpow_natCast, Nat.cast_pow]⟩
    | mul _ _ ihx ihy =>
      obtain ⟨m, rfl⟩ := ihx
      obtain ⟨n, rfl⟩ := ihy
      exact ⟨m * n, by simp⟩
  · rintro ⟨n, rfl⟩
    have h1 : InductiveNatReal 1 := by
      simpa using InductiveNatReal.prime_pow Nat.prime_two InductiveNatReal.zero
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn1
      · obtain rfl : n = 0 := by omega
        simpa using InductiveNatReal.zero
      · simpa using h1
      · set p := n.minFac
        have hp : p.Prime := Nat.minFac_prime (by omega)
        have hdvd : p ∣ n := Nat.minFac_dvd n
        have hp_mem : InductiveNatReal (p : ℝ) := by
          simpa using InductiveNatReal.prime_pow hp h1
        have hlt : n / p < n := Nat.div_lt_self (by omega) hp.one_lt
        have heq : (n : ℝ) = (p : ℝ) * ((n / p : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
        rw [heq]
        exact InductiveNatReal.mul hp_mem (ih (n / p) hlt)

/-- Algebraic inductive definition of the positive integers inside `ℝ` as the closure of `{1}`
under prime-base exponentiation and multiplication (`RPFs.tex` Remark after `def:Natural`). -/
inductive InductivePosNatReal : ℝ → Prop
  | one : InductivePosNatReal 1
  | prime_pow {p : ℕ} (hp : p.Prime) {x : ℝ} (hx : InductivePosNatReal x) :
      InductivePosNatReal ((p : ℝ) ^ x)
  | mul {x y : ℝ} (hx : InductivePosNatReal x) (hy : InductivePosNatReal y) :
      InductivePosNatReal (x * y)

/-- `InductivePosNatReal` generates precisely the positive integers in `ℝ`. -/
theorem inductivePosNatReal_iff (x : ℝ) : InductivePosNatReal x ↔ ∃ n : ℕ, 0 < n ∧ (n : ℝ) = x := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · induction hx with
    | one => exact ⟨1, by omega, by simp⟩
    | prime_pow hp _ ih =>
      obtain ⟨n, _, rfl⟩ := ih
      exact ⟨_, pow_pos hp.pos n, by rw [Real.rpow_natCast, Nat.cast_pow]⟩
    | mul _ _ ihx ihy =>
      obtain ⟨m, hm, rfl⟩ := ihx
      obtain ⟨n, hn, rfl⟩ := ihy
      exact ⟨m * n, Nat.mul_pos hm hn, by simp⟩
  · rintro ⟨n, hn, rfl⟩
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn1
      · simpa using InductivePosNatReal.one
      · set p := n.minFac
        have hp : p.Prime := Nat.minFac_prime (by omega)
        have hdvd : p ∣ n := Nat.minFac_dvd n
        have hp_mem : InductivePosNatReal (p : ℝ) := by
          simpa using InductivePosNatReal.prime_pow hp InductivePosNatReal.one
        have hpos_q : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hdvd) hp.pos
        have hlt : n / p < n := Nat.div_lt_self hn hp.one_lt
        have heq : (n : ℝ) = (p : ℝ) * ((n / p : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
        rw [heq]
        exact InductivePosNatReal.mul hp_mem (ih (n / p) hlt hpos_q)

/-- Algebraic inductive definition of the superrational numbers `𝕊 ⊆ ℝ` (`RPFs.tex`
`def:Superrational`). -/
inductive InductiveSuperrational : ℝ → Prop
  | zero : InductiveSuperrational 0
  | prime_pow {p : ℕ} (hp : p.Prime) {s : ℝ} (hs : InductiveSuperrational s) :
      InductiveSuperrational ((p : ℝ) ^ s)
  | mul {s₁ s₂ : ℝ} (hs₁ : InductiveSuperrational s₁) (hs₂ : InductiveSuperrational s₂) :
      InductiveSuperrational (s₁ * s₂)
  | neg {s : ℝ} (hs : InductiveSuperrational s) : InductiveSuperrational (-s)

/-- The set `𝕊` of superrational numbers inside `ℝ`. -/
def superrational : Set ℝ := { s : ℝ | InductiveSuperrational s }

theorem superrational_def : superrational = { s : ℝ | InductiveSuperrational s } := by rfl

@[simp]
theorem mem_superrational_iff (s : ℝ) : s ∈ superrational ↔ InductiveSuperrational s := by rfl

theorem zero_mem_superrational : (0 : ℝ) ∈ superrational := InductiveSuperrational.zero

theorem prime_rpow_mem_superrational {p : ℕ} (hp : p.Prime) {s : ℝ} (hs : s ∈ superrational) :
    (p : ℝ) ^ s ∈ superrational :=
  InductiveSuperrational.prime_pow hp hs

theorem mul_mem_superrational {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ superrational) (hs₂ : s₂ ∈ superrational) :
    s₁ * s₂ ∈ superrational :=
  InductiveSuperrational.mul hs₁ hs₂

theorem neg_mem_superrational {s : ℝ} (hs : s ∈ superrational) : -s ∈ superrational :=
  InductiveSuperrational.neg hs

theorem one_mem_superrational : (1 : ℝ) ∈ superrational := by
  simpa using prime_rpow_mem_superrational Nat.prime_two zero_mem_superrational

theorem neg_one_mem_superrational : (-1 : ℝ) ∈ superrational :=
  neg_mem_superrational one_mem_superrational

theorem natCast_mem_superrational (n : ℕ) : (n : ℝ) ∈ superrational := by
  have h : InductiveNatReal (n : ℝ) := (inductiveNatReal_iff _).mpr ⟨n, rfl⟩
  generalize (n : ℝ) = x at h
  induction h with
  | zero => exact zero_mem_superrational
  | prime_pow hp _ ih => exact prime_rpow_mem_superrational hp ih
  | mul _ _ ihx ihy => exact mul_mem_superrational ihx ihy

theorem intCast_mem_superrational (z : ℤ) : (z : ℝ) ∈ superrational := by
  cases z with
  | ofNat n => simpa using natCast_mem_superrational n
  | negSucc n =>
    have h : (Int.negSucc n : ℝ) = -((n + 1 : ℕ) : ℝ) := by simp
    rw [h]
    exact neg_mem_superrational (natCast_mem_superrational (n + 1))

private lemma inv_natCast_mem_superrational {n : ℕ} (hn : 0 < n) :
    ((n : ℝ))⁻¹ ∈ superrational := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn1
    · simpa using one_mem_superrational
    · set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hdvd : p ∣ n := Nat.minFac_dvd n
      have hpinv : ((p : ℝ))⁻¹ ∈ superrational := by
        simpa [Real.rpow_neg_one] using prime_rpow_mem_superrational hp neg_one_mem_superrational
      have hpos_q : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hdvd) hp.pos
      have hlt : n / p < n := Nat.div_lt_self hn hp.one_lt
      have heq : ((n : ℝ))⁻¹ = ((p : ℝ))⁻¹ * (((n / p : ℕ) : ℝ))⁻¹ := by
        rw [← mul_inv, show (p : ℝ) * ((n / p : ℕ) : ℝ) = (n : ℝ) from by
          exact_mod_cast Nat.mul_div_cancel' hdvd]
      rw [heq]
      exact mul_mem_superrational hpinv (ih (n / p) hlt hpos_q)

theorem ratCast_mem_superrational (q : ℚ) : (q : ℝ) ∈ superrational := by
  have hq : (q : ℝ) = (q.num : ℝ) * ((q.den : ℝ))⁻¹ := by
    rw [← div_eq_mul_inv, ← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
  rw [hq]
  exact mul_mem_superrational (intCast_mem_superrational q.num)
    (inv_natCast_mem_superrational q.pos)

theorem sqrt_two_mem_superrational : Real.sqrt 2 ∈ superrational := by
  have h : Real.sqrt 2 = (2 : ℝ) ^ ((2 : ℝ) ^ (-1 : ℝ)) := by
    rw [Real.rpow_neg_one, Real.sqrt_eq_rpow, one_div]
  rw [h]
  exact prime_rpow_mem_superrational Nat.prime_two
    (prime_rpow_mem_superrational Nat.prime_two neg_one_mem_superrational)

theorem sqrt_six_mem_superrational : Real.sqrt 6 ∈ superrational := by
  have h3 : Real.sqrt 3 ∈ superrational := by
    have h : Real.sqrt 3 = (3 : ℝ) ^ ((2 : ℝ) ^ (-1 : ℝ)) := by
      rw [Real.rpow_neg_one, Real.sqrt_eq_rpow, one_div]
    rw [h]
    exact prime_rpow_mem_superrational Nat.prime_three
      (prime_rpow_mem_superrational Nat.prime_two neg_one_mem_superrational)
  have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  rw [h6]
  exact mul_mem_superrational sqrt_two_mem_superrational h3

theorem two_rpow_sqrt_two_mem_superrational : (2 : ℝ) ^ Real.sqrt 2 ∈ superrational :=
  prime_rpow_mem_superrational Nat.prime_two sqrt_two_mem_superrational

theorem two_rpow_one_add_sqrt_two_mem_superrational :
    (2 : ℝ) ^ (1 + Real.sqrt 2) ∈ superrational := by
  rw [Real.rpow_add (by norm_num), Real.rpow_one]
  exact mul_mem_superrational (natCast_mem_superrational 2) two_rpow_sqrt_two_mem_superrational

/-- Transcendence of the Gelfond–Schneider constant `2 ^ √2` over `ℚ` via
`TauCeti.transcendental_cpow`. -/
theorem transcendental_two_rpow_sqrt_two : Transcendental ℚ ((2 : ℝ) ^ Real.sqrt 2) := by
  have h2_alg : IsAlgebraic ℚ (2 : ℂ) := by
    simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (2 : ℚ))
  have hsqrt2_alg : IsAlgebraic ℚ ((Real.sqrt 2 : ℝ) : ℂ) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C 2, ?_, ?_⟩
    · intro h0
      have hc := congrArg (fun p : Polynomial ℚ ↦ p.coeff 2) h0
      simp at hc
    · simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast,
        Rat.cast_ofNat, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
  have hsqrt2_irr : ∀ q : ℚ, ((Real.sqrt 2 : ℝ) : ℂ) ≠ (q : ℂ) := fun q hq ↦ by
    have hr : Real.sqrt 2 = (q : ℝ) := Complex.ofReal_injective (by simpa using hq)
    exact irrational_sqrt_two.ne_rat q hr
  have htrans_c : Transcendental ℚ ((2 : ℂ) ^ ((Real.sqrt 2 : ℝ) : ℂ)) :=
    TauCeti.transcendental_cpow h2_alg (by norm_num) (by norm_num) hsqrt2_alg hsqrt2_irr
  have hcast : (((2 : ℝ) ^ Real.sqrt 2 : ℝ) : ℂ) = (2 : ℂ) ^ ((Real.sqrt 2 : ℝ) : ℂ) := by
    simpa using Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt 2)
  intro halg
  have halg_c : IsAlgebraic ℚ (IsScalarTower.toAlgHom ℚ ℝ ℂ ((2 : ℝ) ^ Real.sqrt 2)) :=
    halg.algHom _
  exact htrans_c (hcast ▸ halg_c)

/-- Irrationality of the Gelfond–Schneider constant `2 ^ √2`. -/
theorem irrational_two_rpow_sqrt_two : Irrational ((2 : ℝ) ^ Real.sqrt 2) := by
  rintro ⟨q, hq⟩
  exact transcendental_two_rpow_sqrt_two (hq ▸ isAlgebraic_algebraMap (R := ℚ) (A := ℝ) q)

/-- Inductive characterization of `𝕊` as the smallest subset of `ℝ` containing `0`, `1`, `-1` and
closed under prime-base exponentiation and multiplication (products of finite power towers of
primes with negatable exponents). -/
inductive SignedPrimePowerTower : ℝ → Prop
  | zero : SignedPrimePowerTower 0
  | one : SignedPrimePowerTower 1
  | neg_one : SignedPrimePowerTower (-1)
  | prime_rpow {p : ℕ} (hp : p.Prime) {e : ℝ} (he : SignedPrimePowerTower e) :
      SignedPrimePowerTower ((p : ℝ) ^ e)
  | mul {x y : ℝ} (hx : SignedPrimePowerTower x) (hy : SignedPrimePowerTower y) :
      SignedPrimePowerTower (x * y)

/-- `SignedPrimePowerTower` coincides with `superrational`. -/
theorem signedPrimePowerTower_iff_mem_superrational (x : ℝ) :
    SignedPrimePowerTower x ↔ x ∈ superrational := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · induction hx with
    | zero => exact zero_mem_superrational
    | one => exact one_mem_superrational
    | neg_one => exact neg_one_mem_superrational
    | prime_rpow hp _ ih => exact prime_rpow_mem_superrational hp ih
    | mul _ _ ihx ihy => exact mul_mem_superrational ihx ihy
  · induction hx with
    | zero => exact SignedPrimePowerTower.zero
    | prime_pow hp _ ih => exact SignedPrimePowerTower.prime_rpow hp ih
    | mul _ _ ihx ihy => exact SignedPrimePowerTower.mul ihx ihy
    | neg _ ih =>
      rw [← neg_one_mul]
      exact SignedPrimePowerTower.mul SignedPrimePowerTower.neg_one ih

private lemma rpfRealEval_mem_superrational_aux :
    ∀ k : ℕ, ∀ w : DyckWord, w.semilength = k → rpfRealEval w ∈ superrational := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro w hlen
    by_cases hw : w = 0
    · subst hw; simpa using zero_mem_superrational
    · rw [rpfRealEval_of_ne_zero hw]
      have hsign : (-1 : ℝ) ^ trailingEmptyCount w ∈ superrational := by
        rcases Nat.even_or_odd (trailingEmptyCount w) with he | ho
        · rw [he.neg_one_pow]; exact one_mem_superrational
        · rw [ho.neg_one_pow]; exact neg_one_mem_superrational
      refine mul_mem_superrational hsign ?_
      refine Finset.prod_induction _ (· ∈ superrational)
        (fun _ _ ↦ mul_mem_superrational) one_mem_superrational fun i _ ↦ ?_
      refine prime_rpow_mem_superrational (Nat.prime_nth_prime i.1) ?_
      have hmem : (dyckChunks (rpfRatBasePart w))[i] ∈ dyckChunks w := by
        set c := (dyckChunks (rpfRatBasePart w))[i]
        have hm : c ∈ dyckChunks (rpfRatBasePart w) := List.getElem_mem i.2
        rw [dyckChunks_rpfRatBasePart] at hm
        exact List.mem_of_mem_take hm
      have hlt : (dyckChunks (rpfRatBasePart w))[i].insidePart.semilength < k := by
        rw [← hlen]
        exact lt_of_lt_of_le (DyckWord.semilength_insidePart_lt (mem_dyckChunks_ne_zero hmem))
          (by simpa [dyckChunks_sum w] using semilength_mem_sum_le_of_mem hmem)
      exact ih _ hlt _ rfl

/-- Every `DyckWord` evaluates under `rpfRealEval` to a superrational number. -/
theorem rpfRealEval_mem_superrational (w : DyckWord) : rpfRealEval w ∈ superrational :=
  rpfRealEval_mem_superrational_aux w.semilength w rfl

private lemma rpfRealEval_base_prod_pos (u : DyckWord) :
    0 < ∏ i : Fin (dyckChunks u).length,
      (Nat.nth Nat.Prime i.1 : ℝ) ^ rpfRealEval ((dyckChunks u)[i].insidePart) :=
  Finset.prod_pos fun i _ ↦
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.prime_nth_prime i.1).pos) _

/-- A nonzero `DyckWord` with even `trailingEmptyCount` has strictly positive `rpfRealEval`. -/
theorem rpfRealEval_pos_of_trailingEmptyCount_even {w : DyckWord} (hw : w ≠ 0)
    (heven : Even (trailingEmptyCount w)) : 0 < rpfRealEval w := by
  rw [rpfRealEval_of_ne_zero hw, heven.neg_one_pow, one_mul]
  exact rpfRealEval_base_prod_pos (rpfRatBasePart w)

/-- A nonzero `DyckWord` with odd `trailingEmptyCount` has strictly negative `rpfRealEval`. -/
theorem rpfRealEval_neg_of_trailingEmptyCount_odd {w : DyckWord} (hw : w ≠ 0)
    (hodd : Odd (trailingEmptyCount w)) : rpfRealEval w < 0 := by
  rw [rpfRealEval_of_ne_zero hw, hodd.neg_one_pow, neg_one_mul, neg_lt_zero]
  exact rpfRealEval_base_prod_pos (rpfRatBasePart w)

/-- Sign characterization of `rpfRealEval` on nonzero `DyckWord`s via parity of
`trailingEmptyCount`. -/
theorem rpfRealEval_sign {w : DyckWord} (hw : w ≠ 0) :
    (0 < rpfRealEval w ↔ Even (trailingEmptyCount w)) ∧
      (rpfRealEval w < 0 ↔ Odd (trailingEmptyCount w)) := by
  refine ⟨⟨fun hpos ↦ ?_, rpfRealEval_pos_of_trailingEmptyCount_even hw⟩,
    ⟨fun hneg ↦ ?_, rpfRealEval_neg_of_trailingEmptyCount_odd hw⟩⟩
  · rcases Nat.even_or_odd (trailingEmptyCount w) with he | ho
    · exact he
    · exact absurd (rpfRealEval_neg_of_trailingEmptyCount_odd hw ho) (not_lt_of_gt hpos)
  · rcases Nat.even_or_odd (trailingEmptyCount w) with he | ho
    · exact absurd (rpfRealEval_pos_of_trailingEmptyCount_even hw he) (not_lt_of_gt hneg)
    · exact ho

/-- Every nonzero `DyckWord` has nonzero `rpfRealEval`. -/
theorem rpfRealEval_ne_zero {w : DyckWord} (hw : w ≠ 0) : rpfRealEval w ≠ 0 := by
  rcases Nat.even_or_odd (trailingEmptyCount w) with he | ho
  · exact (rpfRealEval_pos_of_trailingEmptyCount_even hw he).ne'
  · exact (rpfRealEval_neg_of_trailingEmptyCount_odd hw ho).ne

/-- `rpfRealEval w = 0` holds iff `w = 0`. -/
@[simp]
theorem rpfRealEval_eq_zero_iff (w : DyckWord) : rpfRealEval w = 0 ↔ w = 0 :=
  ⟨fun h ↦ by_contra fun hw ↦ rpfRealEval_ne_zero hw h, fun h ↦ h ▸ rpfRealEval_zero⟩

/-! ### Quasiminimal reduction and worked superrational examples -/

/-- Recursive reduction of an arbitrary `DyckWord` into `stdQuasiMinRPFLang` reducing all trailing
and internal runs of empty pairs modulo `2` while preserving `rpfRealEval`. -/
def reduceToQuasiMin (w : DyckWord) : DyckWord :=
  if _ : w = 0 then 0
  else
    ((dyckChunks (rpfRatBasePart w)).attach.map fun ⟨c, _⟩ ↦
      (reduceToQuasiMin c.insidePart).nest).sum +
        contiguousEmptyPairs (trailingEmptyCount w % 2)
termination_by w.semilength
decreasing_by
  have hmem : c ∈ dyckChunks w := by
    have hm : c ∈ dyckChunks (rpfRatBasePart w) := ‹_›
    rw [dyckChunks_rpfRatBasePart] at hm
    exact List.mem_of_mem_take hm
  exact lt_of_lt_of_le (DyckWord.semilength_insidePart_lt (mem_dyckChunks_ne_zero hmem))
    (by simpa [dyckChunks_sum w] using semilength_mem_sum_le_of_mem hmem)

theorem reduceToQuasiMin_def (w : DyckWord) :
    reduceToQuasiMin w =
      if w = 0 then 0
      else
        ((dyckChunks (rpfRatBasePart w)).map fun c ↦
          (reduceToQuasiMin c.insidePart).nest).sum +
            contiguousEmptyPairs (trailingEmptyCount w % 2) := by
  conv_lhs => rw [reduceToQuasiMin]
  split_ifs with hw
  · rfl
  · congr 2
    exact List.ext_getElem (by simp) fun i _ _ ↦ by simp

@[simp]
theorem reduceToQuasiMin_zero : reduceToQuasiMin 0 = 0 := by
  rw [reduceToQuasiMin_def]; simp

/-- `reduceToQuasiMin w = 0` holds iff `w = 0`. -/
@[simp]
theorem reduceToQuasiMin_eq_zero_iff (w : DyckWord) : reduceToQuasiMin w = 0 ↔ w = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ reduceToQuasiMin_zero⟩
  by_contra hw
  rw [reduceToQuasiMin_def, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hw, add_eq_zero] at h
  have hbase_ne : rpfRatBasePart w ≠ 0 := (rpfRatBasePart_add_trailing hw).1
  have hne : dyckChunks (rpfRatBasePart w) ≠ [] := by simpa using hbase_ne
  obtain ⟨c, cs, hcs⟩ := List.exists_cons_of_ne_nil hne
  have h1 := h.1
  rw [hcs, List.map_cons, List.sum_cons, add_eq_zero] at h1
  exact DyckWord.nest_ne_zero h1.1

private lemma reduceToQuasiMin_props :
    ∀ k : ℕ, ∀ w : DyckWord, w.semilength = k →
      (reduceToQuasiMin w).toList ∈ stdQuasiMinRPFLang ∧
        rpfRealEval (reduceToQuasiMin w) = rpfRealEval w := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro w hlen
    by_cases hw : w = 0
    · subst hw
      exact ⟨by simp, by simp⟩
    · set u := rpfRatBasePart w
      set u' := ((dyckChunks u).map fun c ↦ (reduceToQuasiMin c.insidePart).nest).sum
      have hred : reduceToQuasiMin w = u' + contiguousEmptyPairs (trailingEmptyCount w % 2) := by
        rw [reduceToQuasiMin_def, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hw]
      have hchunks_u' : dyckChunks u' =
          (dyckChunks u).map fun c ↦ (reduceToQuasiMin c.insidePart).nest :=
        dyckChunks_sum_nest _ _
      have hu_ne : u ≠ 0 := (rpfRatBasePart_add_trailing hw).1
      have hne_u : dyckChunks u ≠ [] := by simpa using hu_ne
      have hu'_ne : u' ≠ 0 := fun h0 ↦ by
        have hc := congrArg dyckChunks h0
        rw [hchunks_u', dyckChunks_zero] at hc
        exact hne_u (List.map_eq_nil_iff.mp hc)
      have hih_c : ∀ c ∈ dyckChunks u,
          (reduceToQuasiMin c.insidePart).toList ∈ stdQuasiMinRPFLang ∧
            rpfRealEval (reduceToQuasiMin c.insidePart) = rpfRealEval c.insidePart := by
        intro c hc
        have hcw : c ∈ dyckChunks w := by
          rw [dyckChunks_rpfRatBasePart] at hc; exact List.mem_of_mem_take hc
        have hlt : c.insidePart.semilength < k := by
          rw [← hlen]
          exact lt_of_lt_of_le (DyckWord.semilength_insidePart_lt (mem_dyckChunks_ne_zero hcw))
            (by simpa [dyckChunks_sum w] using semilength_mem_sum_le_of_mem hcw)
        exact ih _ hlt _ rfl
      have htec_base : trailingEmptyCount (reduceToQuasiMin w) = trailingEmptyCount w % 2 ∧
          rpfRatBasePart (reduceToQuasiMin w) = u' := by
        rcases trailingEmptyCount_split w with ⟨m, rfl, _⟩ | ⟨v, hv, hlast_v, hw_eq⟩
        · rcases m with _ | m'
          · exact absurd contiguousEmptyPairs_zero hw
          · have hu_ep : u = emptyPair := rpfRatBasePart_contiguousEmptyPairs_succ m'
            have hu'_ep : u' = emptyPair := by simp [u', hu_ep, emptyPair_def]
            rw [hred, hu'_ep, ← contiguousEmptyPairs_one, ← contiguousEmptyPairs_add,
              trailingEmptyCount_contiguousEmptyPairs, show 1 + trailingEmptyCount
                (contiguousEmptyPairs (m' + 1)) % 2 =
                (trailingEmptyCount (contiguousEmptyPairs (m' + 1)) % 2) + 1 by omega,
              rpfRatBasePart_contiguousEmptyPairs_succ]
            exact ⟨by omega, contiguousEmptyPairs_one.symm⟩
        · have hu_eq : u = v := by
            dsimp only [u]; conv_lhs => rw [hw_eq]
            exact rpfRatBasePart_add_contiguousEmptyPairs hv hlast_v _
          have hlast_u : (dyckChunks u).getLast (by simpa using hu_ne) ≠ emptyPair := by
            subst hu_eq; exact hlast_v
          have hlast_u' : (dyckChunks u').getLast (by simpa using hu'_ne) ≠ emptyPair := by
            rw [List.getLast_eq_getElem]
            simp only [hchunks_u', List.length_map, List.getElem_map]
            intro heq
            have h0 : reduceToQuasiMin
                ((dyckChunks u)[(dyckChunks u).length - 1]'(Nat.sub_lt
                  (List.length_pos_iff.mpr hne_u) one_pos)).insidePart = 0 := by
              simpa [emptyPair_def] using congrArg DyckWord.insidePart heq
            rw [reduceToQuasiMin_eq_zero_iff] at h0
            apply hlast_u
            rw [List.getLast_eq_getElem]
            conv_lhs => rw [chunk_eq_insidePart_nest (List.getElem_mem _), h0, ← emptyPair_def]
          rw [hred]
          exact ⟨trailingEmptyCount_add_contiguousEmptyPairs hu'_ne hlast_u' _,
            rpfRatBasePart_add_contiguousEmptyPairs hu'_ne hlast_u' _⟩
      refine ⟨?_, ?_⟩
      · rw [toList_mem_stdQuasiMinRPFLang_iff_chunks]
        refine ⟨by rw [htec_base.1]; omega, fun c hc ↦ ?_⟩
        rw [hred, dyckChunks_add, dyckChunks_contiguousEmptyPairs, List.mem_append] at hc
        rcases hc with hc | hc
        · rw [hchunks_u', List.mem_map] at hc
          rcases hc with ⟨c₀, hc₀, rfl⟩
          rw [DyckWord.insidePart_nest]
          exact (hih_c c₀ hc₀).1
        · rw [(List.mem_replicate.mp hc).2]
          simp [emptyPair_def]
      · have hred_ne : reduceToQuasiMin w ≠ 0 := (reduceToQuasiMin_eq_zero_iff w).not.mpr hw
        have hprod_red :
            (∏ i : Fin (dyckChunks (rpfRatBasePart (reduceToQuasiMin w))).length,
              (Nat.nth Nat.Prime i.1 : ℝ) ^
                rpfRealEval ((dyckChunks (rpfRatBasePart (reduceToQuasiMin w)))[i].insidePart)) =
            ∏ i : Fin (dyckChunks u').length,
              (Nat.nth Nat.Prime i.1 : ℝ) ^ rpfRealEval ((dyckChunks u')[i].insidePart) :=
          congrArg (fun d : DyckWord ↦ ∏ i : Fin (dyckChunks d).length,
            (Nat.nth Nat.Prime i.1 : ℝ) ^ rpfRealEval ((dyckChunks d)[i].insidePart)) htec_base.2
        rw [rpfRealEval_of_ne_zero hred_ne, rpfRealEval_of_ne_zero hw, htec_base.1, hprod_red]
        have hsign : (-1 : ℝ) ^ (trailingEmptyCount w % 2) = (-1 : ℝ) ^ trailingEmptyCount w := by
          rcases Nat.even_or_odd (trailingEmptyCount w) with ⟨r, hr⟩ | ⟨r, hr⟩
          · rw [hr, show (r + r) % 2 = 0 by omega, pow_zero]
            exact (Even.neg_one_pow ⟨r, rfl⟩).symm
          · rw [hr, show (2 * r + 1) % 2 = 1 by omega, pow_one]
            exact (Odd.neg_one_pow ⟨r, rfl⟩).symm
        rw [hsign]; congr 1
        have hlen_eq : (dyckChunks u').length = (dyckChunks u).length := by simp [hchunks_u']
        refine Finset.prod_bij (fun i _ ↦ ⟨i.1, hlen_eq ▸ i.2⟩) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun j _ ↦ ⟨⟨j.1, hlen_eq.symm ▸ j.2⟩, Finset.mem_univ _, Fin.ext rfl⟩) fun i _ ↦ ?_
        have hi_u : i.1 < (dyckChunks u).length := hlen_eq ▸ i.2
        have hget : (dyckChunks u')[i] =
            (reduceToQuasiMin (dyckChunks u)[i.1].insidePart).nest := by
          simp [hchunks_u']
        change (Nat.nth Nat.Prime i.1 : ℝ) ^ rpfRealEval ((dyckChunks u')[i].insidePart) =
          (Nat.nth Nat.Prime i.1 : ℝ) ^ rpfRealEval ((dyckChunks u)[i.1].insidePart)
        rw [hget, DyckWord.insidePart_nest, (hih_c _ (List.getElem_mem hi_u)).2]

/-- Every `reduceToQuasiMin w` belongs to `stdQuasiMinRPFLang`. -/
theorem reduceToQuasiMin_mem_stdQuasiMinRPFLang (w : DyckWord) :
    (reduceToQuasiMin w).toList ∈ stdQuasiMinRPFLang :=
  (reduceToQuasiMin_props w.semilength w rfl).1

/-- `reduceToQuasiMin` preserves `rpfRealEval`. -/
theorem rpfRealEval_reduceToQuasiMin (w : DyckWord) :
    rpfRealEval (reduceToQuasiMin w) = rpfRealEval w :=
  (reduceToQuasiMin_props w.semilength w rfl).2

/-- Restricting `rpfRealEval` to `stdQuasiMinRPFLang` attains the full range of `rpfRealEval` on
all Dyck words. -/
theorem rpfRealEval_image_stdQuasiMinRPFLang_eq_range :
    rpfRealEval '' { d : DyckWord | d.toList ∈ stdQuasiMinRPFLang } = Set.range rpfRealEval := by
  ext x
  simp only [Set.mem_image, Set.mem_range]
  exact ⟨fun ⟨d, _, h⟩ ↦ ⟨d, h⟩, fun ⟨w, h⟩ ↦
    ⟨reduceToQuasiMin w, reduceToQuasiMin_mem_stdQuasiMinRPFLang w,
      (rpfRealEval_reduceToQuasiMin w).trans h⟩⟩

/-- Worked `v4` example (`RPFs.tex` `ex:SpellingOfGelfondSchneider`): `(((()())))` evaluates to
`2 ^ √2`. -/
theorem rpfRealEval_example_gelfond_schneider :
    rpfRealEval ratCounterexampleWord.nest = (2 : ℝ) ^ Real.sqrt 2 := by
  rw [rpfRealEval_nest, rpfRealEval_ratCounterexampleWord]

/-- Worked `v4` toggling example (`RPFs.tex` Section 4): successive inflations inside `((()))`
alternate between `4` and `√2`. -/
theorem rpfRealEval_toggling_four_sqrt_two (k : ℕ) :
    rpfRealEval (((0 : DyckWord).nest + contiguousEmptyPairs k).nest.nest) =
      if Even k then (4 : ℝ) else Real.sqrt 2 := by
  rw [rpfRealEval_nest, rpfRealEval_nest, ← emptyPair_def,
    rpfRealEval_add_contiguousEmptyPairs emptyPair_ne_zero k, rpfRealEval_emptyPair, mul_one]
  split_ifs with he
  · rw [he.neg_one_pow, Real.rpow_one]
    norm_num
  · rw [(Nat.not_even_iff_odd.mp he).neg_one_pow, Real.rpow_neg_one, Real.sqrt_eq_rpow, one_div]

/-! ### Disproofs for `def:MostSignificantPrimeBase` and
`def:Nonsurjective_Superrational_Spelling` -/

/-- No negative real number equals a finite product `∏ p_i^{a_i}` of real prime powers, refuting
the omitted `|·|` in `RPFs.tex` `def:MostSignificantPrimeBase` even over real exponents. -/
theorem not_exists_prod_nthPrime_rpow_of_neg {s : ℝ} (hs : s < 0) :
    ¬ ∃ (m : ℕ) (a : Fin m → ℝ), (∏ i : Fin m, (Nat.nth Nat.Prime i.1 : ℝ) ^ a i) = s := by
  rintro ⟨m, a, hprod⟩
  have hpos : 0 < ∏ i : Fin m, (Nat.nth Nat.Prime i.1 : ℝ) ^ a i :=
    Finset.prod_pos fun i _ ↦
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.prime_nth_prime i.1).pos) _
  linarith

private lemma prod_nthPrime_zpow_eq_ratCast (m : ℕ) (a : Fin m → ℤ) :
    (∏ i : Fin m, (Nat.nth Nat.Prime i.1 : ℝ) ^ a i) =
      ((∏ i : Fin m, (Nat.nth Nat.Prime i.1 : ℚ) ^ a i : ℚ) : ℝ) := by
  push_cast; rfl

/-- `√2 ∈ superrational` cannot be written as a finite integer-exponent prime-power product,
refuting the `"integer sequence"` clause in `RPFs.tex` `def:MostSignificantPrimeBase` and
`def:Nonsurjective_Superrational_Spelling`. -/
theorem not_exists_prod_nthPrime_zpow_eq_sqrt_two :
    ¬ ∃ (m : ℕ) (a : Fin m → ℤ),
      (∏ i : Fin m, (Nat.nth Nat.Prime i.1 : ℝ) ^ a i) = Real.sqrt 2 := by
  rintro ⟨m, a, hprod⟩
  rw [prod_nthPrime_zpow_eq_ratCast] at hprod
  exact irrational_sqrt_two.ne_rat _ hprod.symm

/-- `2 ^ √2 ∈ superrational` cannot be written as a finite integer-exponent prime-power product. -/
theorem not_exists_prod_nthPrime_zpow_eq_two_rpow_sqrt_two :
    ¬ ∃ (m : ℕ) (a : Fin m → ℤ),
      (∏ i : Fin m, (Nat.nth Nat.Prime i.1 : ℝ) ^ a i) = (2 : ℝ) ^ Real.sqrt 2 := by
  rintro ⟨m, a, hprod⟩
  rw [prod_nthPrime_zpow_eq_ratCast] at hprod
  exact irrational_two_rpow_sqrt_two.ne_rat _ hprod.symm

end Papers.arxiv_2102_02777
