module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ehud Friedgut, Gil Kalai, and Assaf Naor,
"FKN, first proof, rewritten", arXiv:2105.03246 (v1, 2021-05-06),
https://arxiv.org/abs/2105.03246. Original paper copyright (c) 2021 Ehud Friedgut, Gil Kalai,
and Assaf Naor, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2105_03246.Defs

/-!
# Balancing Extension for `{0, 1}`-Valued Boolean Functions (`arxiv-2105.03246`)

Symmetrization and balancing extension from `{0, 1}^n` to `{0, 1}^{n+1}`, exact Walsh–Fourier
coefficients, high-degree Fourier tail invariance, and dictator/constant $L^2$-distance transfer
identities from Friedgut–Kalai–Naor, *FKN, first proof, rewritten* (`arXiv:2105.03246v1`),
corresponding to lines 116–121 of `main.tex`.

## Main declarations

- `Papers.arxiv_2105_03246.fknBalancedExt`,
  `Papers.arxiv_2105_03246.IsZeroOneValued.fknBalancedExt`,
  `Papers.arxiv_2105_03246.cubeExpect_fknBalancedExt`,
  `Papers.arxiv_2105_03246.IsZeroOneValued.cubeLpNorm_two_fknBalancedExt_sq`: balancing
  extension $g : \{0, 1\}^{n+1} \to \mathbb{R}$ with expectation $1/2$.
- `Papers.arxiv_2105_03246.fourierCoeff_fknBalancedExt_empty`,
  `Papers.arxiv_2105_03246.fourierCoeff_fknBalancedExt_singleton_last`,
  `Papers.arxiv_2105_03246.fourierCoeff_fknBalancedExt_image_castSucc`,
  `Papers.arxiv_2105_03246.fourierCoeff_fknBalancedExt_insert_last_image_castSucc`,
  `Papers.arxiv_2105_03246.fourierCoeff_fknBalancedExt_singleton_castSucc`,
  `Papers.arxiv_2105_03246.highDegreeFourierWeight_fknBalancedExt`: exact Walsh–Fourier
  expansion and high-degree Fourier tail invariance of the balancing extension.
- Dictator and anti-dictator $L^2$-distance reductions back to the original function:
  `Papers.arxiv_2105_03246.cubeLpNorm_two_fknBalancedExt_sub_coordBit_last_sq`,
  `Papers.arxiv_2105_03246.cubeLpNorm_two_fknBalancedExt_sub_antiCoordBit_last_sq`,
  `Papers.arxiv_2105_03246.cubeLpNorm_two_fknBalancedExt_sub_coordBit_castSucc_sq`,
  `Papers.arxiv_2105_03246.cubeLpNorm_two_fknBalancedExt_sub_antiCoordBit_castSucc_sq`,
  `Papers.arxiv_2105_03246.cubeLpNorm_two_sq_or_exists_sub_coordBit_le`,
`Papers.arxiv_2105_03246.IsZeroOneValued.cubeLpNorm_two_fknBalancedExt_sub_antiCoordBit_last_sq`,
  and
`Papers.arxiv_2105_03246.IsZeroOneValued.one_sub_cubeLpNorm_two_sq_or_exists_sub_antiCoordBit_le`.
-/

public section
noncomputable section

namespace Papers.arxiv_2105_03246

open BooleanFunction
open scoped BigOperators BooleanFunction
open CommunicationComplexity (boolSign_false boolSign_true)

local notation "σ" => CommunicationComplexity.boolSign
local notation "Ω[" ι "]" => (ι → Bool)

/-! ### Balancing Extension to `Fin (n + 1) → Bool` -/

section BalancedExtension

private def boolCubeSnocEquiv (n : ℕ) : Ω[Fin n] × Bool ≃ Ω[Fin (n + 1)] where
  toFun p := Fin.snoc p.1 p.2
  invFun x := (x ∘ Fin.castSucc, x (Fin.last n))
  left_inv p := by
    rcases p with ⟨y, b⟩; dsimp only
    exact Prod.ext (funext fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ Bool) b y i)
      (Fin.snoc_last (α := fun _ ↦ Bool) b y)
  right_inv x := by
    ext i; exact Fin.lastCases (Fin.snoc_last _ _)
      (fun j ↦ Fin.snoc_castSucc (α := fun _ ↦ Bool) _ _ j) i

private lemma sum_boolCube_fin_eq {n : ℕ} (G : Ω[Fin n] → ℝ) :
    (@Finset.sum Ω[Fin n] ℝ _ (@Finset.univ Ω[Fin n] instFintypeBoolCube) G) =
      ∑ x : Ω[Fin n], G x := by
  congr 1; ext x; simp [@Finset.mem_univ _ Pi.instFintype]

private lemma cubeExpect_fin_succ {n : ℕ} (G : Ω[Fin (n + 1)] → ℝ) :
    cubeExpect G =
      (cubeExpect (fun y ↦ G (Fin.snoc y false)) +
        cubeExpect (fun y ↦ G (Fin.snoc y true))) / 2 := by
  rw [cubeExpect_def, cubeExpect_def, cubeExpect_def, Fintype.card_fin, Fintype.card_fin,
    sum_boolCube_fin_eq, sum_boolCube_fin_eq, sum_boolCube_fin_eq]
  have hsum : (∑ x : Ω[Fin (n + 1)], G x) =
      (∑ y : Ω[Fin n], G (Fin.snoc y false)) + ∑ y : Ω[Fin n], G (Fin.snoc y true) := by
    rw [← (boolCubeSnocEquiv n).sum_comp, Fintype.sum_prod_type]
    simp only [boolCubeSnocEquiv, Equiv.coe_fn_mk, Fintype.sum_bool, Finset.sum_add_distrib]; ring
  rw [hsum, pow_succ]; ring

private def finsetSuccEquiv (n : ℕ) : Finset (Fin n) × Bool ≃ Finset (Fin (n + 1)) where
  toFun p := if p.2 then insert (Fin.last n) (p.1.image Fin.castSucc) else p.1.image Fin.castSucc
  invFun T :=
    (T.preimage Fin.castSucc (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h), decide (Fin.last n ∈ T))
  left_inv p := by
    rcases p with ⟨S, b⟩
    have hnot : Fin.last n ∉ S.image Fin.castSucc := by
      simp only [Finset.mem_image]; rintro ⟨i, _, hi⟩; exact (Fin.castSucc_lt_last i).ne hi
    refine Prod.ext ?_ ?_
    · ext i; cases b <;> simp [Fin.castSucc_inj]
    · cases b <;> simp [hnot]
  right_inv T := by
    ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · by_cases hmem : Fin.last n ∈ T <;>
        simp [hmem, Finset.mem_image, (Fin.castSucc_lt_last _).ne]
    · by_cases hmem : Fin.last n ∈ T
      · simp only [hmem, decide_eq_true_eq, ↓reduceIte, Finset.mem_insert,
          (Fin.castSucc_lt_last i).ne, false_or, Finset.mem_image, Fin.castSucc_inj,
          exists_eq_right]
        exact Finset.mem_preimage
      · simp only [hmem, decide_eq_true_eq, ↓reduceIte, Finset.mem_image, Fin.castSucc_inj,
          exists_eq_right]
        exact Finset.mem_preimage

/-- The balancing extension $g : \{0, 1\}^{n+1} \to \mathbb{R}$ of
$f : \{0, 1\}^n \to \mathbb{R}$ defined by
$g(y, x_{n+1}) := f(y)\frac{1 + \chi_{n+1}(x)}{2} + (1 - f(\bar{y}))\frac{1 - \chi_{n+1}(x)}{2}$. -/
def fknBalancedExt {n : ℕ} (f : Ω[Fin n] → ℝ) (x : Ω[Fin (n + 1)]) : ℝ :=
  f (x ∘ Fin.castSucc) * ((1 + walshChar {Fin.last n} x) / 2) +
    (1 - f (antipodal (x ∘ Fin.castSucc))) * ((1 - walshChar {Fin.last n} x) / 2)

lemma fknBalancedExt_def {n : ℕ} (f : Ω[Fin n] → ℝ) (x : Ω[Fin (n + 1)]) :
    fknBalancedExt f x =
      f (x ∘ Fin.castSucc) * ((1 + walshChar {Fin.last n} x) / 2) +
        (1 - f (antipodal (x ∘ Fin.castSucc))) * ((1 - walshChar {Fin.last n} x) / 2) := by rfl

@[simp, grind =]
lemma fknBalancedExt_snoc_false {n : ℕ} (f : Ω[Fin n] → ℝ) (y : Ω[Fin n]) :
    fknBalancedExt f (Fin.snoc y false) = f y := by
  have hcast : (Fin.snoc y false) ∘ Fin.castSucc = y :=
    funext fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ Bool) false y i
  rw [fknBalancedExt_def, hcast, walshChar_singleton, Fin.snoc_last, boolSign_false]; ring

@[simp, grind =]
lemma fknBalancedExt_snoc_true {n : ℕ} (f : Ω[Fin n] → ℝ) (y : Ω[Fin n]) :
    fknBalancedExt f (Fin.snoc y true) = 1 - f (antipodal y) := by
  have hcast : (Fin.snoc y true) ∘ Fin.castSucc = y :=
    funext fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ Bool) true y i
  rw [fknBalancedExt_def, hcast, walshChar_singleton, Fin.snoc_last, boolSign_true]; ring

/-- The balancing extension preserves the $\{0, 1\}$-valued property. -/
theorem IsZeroOneValued.fknBalancedExt {n : ℕ} {f : Ω[Fin n] → ℝ} (hf : IsZeroOneValued f) :
    IsZeroOneValued (Papers.arxiv_2105_03246.fknBalancedExt f) := by
  rw [isZeroOneValued_iff]
  intro x
  rw [← (boolCubeSnocEquiv n).right_inv x]
  dsimp only [boolCubeSnocEquiv, Equiv.coe_fn_mk]
  cases x (Fin.last n)
  · rw [fknBalancedExt_snoc_false]; exact isZeroOneValued_iff.mp hf _
  · rw [fknBalancedExt_snoc_true]; exact isZeroOneValued_iff.mp hf.comp_antipodal.one_sub _

/-- The balancing extension always has expectation $\mathbb{E}[g] = 1/2$. -/
theorem cubeExpect_fknBalancedExt {n : ℕ} (f : Ω[Fin n] → ℝ) :
    cubeExpect (fknBalancedExt f) = 1 / 2 := by
  rw [cubeExpect_fin_succ]
  simp only [fknBalancedExt_snoc_false, fknBalancedExt_snoc_true, cubeExpect_sub,
    cubeExpect_const, cubeExpect_antipodal]
  ring

/-- For $\{0, 1\}$-valued $f$, the balancing extension satisfies $\|g\|_2^2 = 1/2$. -/
theorem IsZeroOneValued.cubeLpNorm_two_fknBalancedExt_sq {n : ℕ} {f : Ω[Fin n] → ℝ}
    (hf : IsZeroOneValued f) :
    cubeLpNorm 2 (Papers.arxiv_2105_03246.fknBalancedExt f) ^ 2 = 1 / 2 := by
  rw [hf.fknBalancedExt.cubeLpNorm_two_sq_eq_cubeExpect, cubeExpect_fknBalancedExt]

private lemma walshChar_image_castSucc_snoc {n : ℕ} (S : Finset (Fin n)) (y : Ω[Fin n])
    (b : Bool) : walshChar (S.image Fin.castSucc) (Fin.snoc y b) = walshChar S y := by
  rw [walshChar_def, walshChar_def, Finset.prod_image (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h)]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [Fin.snoc_castSucc (α := fun _ ↦ Bool) b y i]

private lemma walshChar_insert_last_image_castSucc_snoc {n : ℕ} (S : Finset (Fin n))
    (y : Ω[Fin n]) (b : Bool) :
    walshChar (insert (Fin.last n) (S.image Fin.castSucc)) (Fin.snoc y b) =
      σ b * walshChar S y := by
  have hnot : Fin.last n ∉ S.image Fin.castSucc := by
    simp only [Finset.mem_image]; rintro ⟨i, _, hi⟩; exact (Fin.castSucc_lt_last i).ne hi
  rw [walshChar_insert hnot, Fin.snoc_last, walshChar_image_castSucc_snoc]

/-- Constant Fourier coefficient of `Papers.arxiv_2105_03246.fknBalancedExt`:
$\widehat{g}(\emptyset) = 1/2$. -/
theorem fourierCoeff_fknBalancedExt_empty {n : ℕ} (f : Ω[Fin n] → ℝ) :
    fourierCoeff (fknBalancedExt f) ∅ = 1 / 2 := by
  rw [fourierCoeff_empty, cubeExpect_fknBalancedExt]

/-- Last-coordinate linear Fourier coefficient of `Papers.arxiv_2105_03246.fknBalancedExt`:
$\widehat{g}(\{n\}) = \mathbb{E}[f] - 1/2$. -/
theorem fourierCoeff_fknBalancedExt_singleton_last {n : ℕ} (f : Ω[Fin n] → ℝ) :
    fourierCoeff (fknBalancedExt f) {Fin.last n} = cubeExpect f - 1 / 2 := by
  rw [fourierCoeff_def, cubeInner_def, cubeExpect_fin_succ]
  simp only [fknBalancedExt_snoc_false, fknBalancedExt_snoc_true, walshChar_singleton,
    Fin.snoc_last, boolSign_false, boolSign_true, mul_one, mul_neg_one, neg_sub, cubeExpect_sub,
    cubeExpect_antipodal, cubeExpect_const]
  ring

private lemma fourierCoeff_fknBalancedExt_image_castSucc_raw {n : ℕ} (f : Ω[Fin n] → ℝ)
    (S : Finset (Fin n)) :
    fourierCoeff (fknBalancedExt f) (S.image Fin.castSucc) =
      (fourierCoeff f S + (if S.Nonempty then 0 else 1) -
        (-1 : ℝ) ^ S.card * fourierCoeff f S) / 2 := by
  rw [fourierCoeff_def, cubeInner_def, cubeExpect_fin_succ]
  simp_rw [fknBalancedExt_snoc_false, fknBalancedExt_snoc_true, walshChar_image_castSucc_snoc,
    sub_mul, one_mul, cubeExpect_sub, ← cubeInner_def, ← fourierCoeff_def]
  rw [cubeExpect_walshChar, fourierCoeff_antipodal]; ring

private lemma fourierCoeff_fknBalancedExt_insert_last_raw {n : ℕ} (f : Ω[Fin n] → ℝ)
    (S : Finset (Fin n)) :
    fourierCoeff (fknBalancedExt f) (insert (Fin.last n) (S.image Fin.castSucc)) =
      (fourierCoeff f S - (if S.Nonempty then 0 else 1) +
        (-1 : ℝ) ^ S.card * fourierCoeff f S) / 2 := by
  rw [fourierCoeff_def, cubeInner_def, cubeExpect_fin_succ]
  simp_rw [fknBalancedExt_snoc_false, fknBalancedExt_snoc_true,
    walshChar_insert_last_image_castSucc_snoc, boolSign_false, boolSign_true, one_mul, neg_one_mul,
    mul_neg, cubeExpect_neg, sub_mul, one_mul, cubeExpect_sub, ← cubeInner_def,
    ← fourierCoeff_def]
  rw [cubeExpect_walshChar, fourierCoeff_antipodal]; ring

/-- Nonempty embedded subsets $S \subseteq \mathrm{Fin}\,n$:
$\widehat{g}(S) = 0$ if $|S|$ is even, and $\widehat{g}(S) = \widehat{f}(S)$ if $|S|$ is odd. -/
theorem fourierCoeff_fknBalancedExt_image_castSucc {n : ℕ} (f : Ω[Fin n] → ℝ)
    {S : Finset (Fin n)} (hS : S.Nonempty) :
    fourierCoeff (fknBalancedExt f) (S.image Fin.castSucc) =
      if Even S.card then 0 else fourierCoeff f S := by
  rw [fourierCoeff_fknBalancedExt_image_castSucc_raw, ite_eq_left_iff.mpr (fun h ↦ absurd hS h)]
  split_ifs with hev
  · rw [hev.neg_one_pow]; ring
  · rw [(Nat.not_even_iff_odd.mp hev).neg_one_pow]; ring

/-- Nonempty embedded subsets with the last coordinate adjoined:
$\widehat{g}(S \cup \{n\}) = \widehat{f}(S)$ if $|S|$ is even, and $0$ if $|S|$ is odd. -/
theorem fourierCoeff_fknBalancedExt_insert_last_image_castSucc {n : ℕ} (f : Ω[Fin n] → ℝ)
    {S : Finset (Fin n)} (hS : S.Nonempty) :
    fourierCoeff (fknBalancedExt f) (insert (Fin.last n) (S.image Fin.castSucc)) =
      if Even S.card then fourierCoeff f S else 0 := by
  rw [fourierCoeff_fknBalancedExt_insert_last_raw, ite_eq_left_iff.mpr (fun h ↦ absurd hS h)]
  split_ifs with hev
  · rw [hev.neg_one_pow]; ring
  · rw [(Nat.not_even_iff_odd.mp hev).neg_one_pow]; ring

/-- Embedded singleton Fourier coefficients of `Papers.arxiv_2105_03246.fknBalancedExt`:
$\widehat{g}(\{i\}) = \widehat{f}(\{i\})$. -/
theorem fourierCoeff_fknBalancedExt_singleton_castSucc {n : ℕ} (f : Ω[Fin n] → ℝ) (i : Fin n) :
    fourierCoeff (fknBalancedExt f) {i.castSucc} = fourierCoeff f {i} := by
  rw [← Finset.image_singleton,
    fourierCoeff_fknBalancedExt_image_castSucc f (Finset.singleton_nonempty i)]
  simp

/-- Exact preservation of the high-degree Fourier tail under
`Papers.arxiv_2105_03246.fknBalancedExt`:
$\sum_{|T| > 1} \widehat{g}(T)^2 = \sum_{|S| > 1} \widehat{f}(S)^2$. -/
theorem highDegreeFourierWeight_fknBalancedExt {n : ℕ} (f : Ω[Fin n] → ℝ) :
    highDegreeFourierWeight (fknBalancedExt f) = highDegreeFourierWeight f := by
  rw [highDegreeFourierWeight_def, highDegreeFourierWeight_def, Finset.sum_filter,
    Finset.sum_filter, ← (finsetSuccEquiv n).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Fintype.sum_bool]
  simp only [finsetSuccEquiv, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte]
  have hnot : Fin.last n ∉ S.image Fin.castSucc := by
    simp only [Finset.mem_image]; rintro ⟨i, _, hi⟩; exact (Fin.castSucc_lt_last i).ne hi
  have hcard1 : (S.image Fin.castSucc).card = S.card :=
    Finset.card_image_of_injective S (fun _ _ h ↦ Fin.castSucc_inj.mp h)
  have hcard2 : (insert (Fin.last n) (S.image Fin.castSucc)).card = S.card + 1 := by
    rw [Finset.card_insert_of_notMem hnot, hcard1]
  rcases Nat.lt_trichotomy S.card 1 with h0 | h1 | hgt
  · have hs0 : S.card = 0 := by omega
    rw [hcard1, hcard2, hs0]; simp
  · have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hodd : ¬ Even S.card := by rw [h1]; exact Nat.not_even_one
    rw [hcard1, hcard2, h1, fourierCoeff_fknBalancedExt_insert_last_image_castSucc f hne,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hodd)]
    simp
  · have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hgt1 : 1 < S.card + 1 := by omega
    rw [hcard1, hcard2, ite_eq_left_iff.mpr (fun h ↦ absurd hgt h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hgt1 h),
      fourierCoeff_fknBalancedExt_image_castSucc f hne,
      fourierCoeff_fknBalancedExt_insert_last_image_castSucc f hne]
    by_cases hev : Even S.card <;> simp [hev, hgt, add_comm]

private lemma coordBit_last_snoc_false {n : ℕ} (y : Ω[Fin n]) :
    coordBit (Fin.last n) (Fin.snoc y false) = 0 := by simp [Fin.snoc_last]

private lemma coordBit_last_snoc_true {n : ℕ} (y : Ω[Fin n]) :
    coordBit (Fin.last n) (Fin.snoc y true) = 1 := by simp [Fin.snoc_last]

private lemma coordBit_castSucc_snoc {n : ℕ} (i : Fin n) (y : Ω[Fin n]) (b : Bool) :
    coordBit i.castSucc (Fin.snoc y b) = coordBit i y := by
  simp [Fin.snoc_castSucc (α := fun _ ↦ Bool)]

private lemma antiCoordBit_castSucc_snoc {n : ℕ} (i : Fin n) (y : Ω[Fin n]) (b : Bool) :
    antiCoordBit i.castSucc (Fin.snoc y b) = antiCoordBit i y := by
  simp [Fin.snoc_castSucc (α := fun _ ↦ Bool)]

/-- Squared $L^2$ distance from `Papers.arxiv_2105_03246.fknBalancedExt f` to the added
coordinate dictator $x_{n+1}$ equals $\|f\|_2^2$. -/
theorem cubeLpNorm_two_fknBalancedExt_sub_coordBit_last_sq {n : ℕ} (f : Ω[Fin n] → ℝ) :
    cubeLpNorm 2 (fknBalancedExt f - coordBit (Fin.last n)) ^ 2 = cubeLpNorm 2 f ^ 2 := by
  rw [cubeLpNorm_two_sq, cubeLpNorm_two_sq]
  change cubeExpect (fun x ↦ (fknBalancedExt f x - coordBit (Fin.last n) x) ^ 2) = _
  rw [cubeExpect_fin_succ]
  simp only [fknBalancedExt_snoc_false, fknBalancedExt_snoc_true, coordBit_last_snoc_false,
    coordBit_last_snoc_true, sub_zero, show ∀ a : ℝ, (1 - a - 1) ^ 2 = a ^ 2 from fun _ ↦ by ring]
  rw [cubeExpect_antipodal (fun y ↦ f y ^ 2)]; ring

/-- Squared $L^2$ distance from `Papers.arxiv_2105_03246.fknBalancedExt f` to the added
coordinate anti-dictator $1 - x_{n+1}$ equals $\|1 - f\|_2^2$. -/
theorem cubeLpNorm_two_fknBalancedExt_sub_antiCoordBit_last_sq {n : ℕ} (f : Ω[Fin n] → ℝ) :
    cubeLpNorm 2 (fknBalancedExt f - antiCoordBit (Fin.last n)) ^ 2 =
      cubeLpNorm 2 (fun y ↦ 1 - f y) ^ 2 := by
  rw [cubeLpNorm_two_sq, cubeLpNorm_two_sq]
  change cubeExpect (fun x ↦ (fknBalancedExt f x - antiCoordBit (Fin.last n) x) ^ 2) = _
  rw [cubeExpect_fin_succ]
  simp only [fknBalancedExt_snoc_false, fknBalancedExt_snoc_true, antiCoordBit_def,
    coordBit_last_snoc_false, coordBit_last_snoc_true, sub_zero, sub_self,
    show ∀ a : ℝ, (a - 1) ^ 2 = (1 - a) ^ 2 from fun _ ↦ by ring]
  rw [cubeExpect_antipodal (fun y ↦ (1 - f y) ^ 2)]; ring

/-- For $\{0, 1\}$-valued $f$, squared $L^2$ distance from
`Papers.arxiv_2105_03246.fknBalancedExt f` to $1 - x_{n+1}$ equals $1 - \|f\|_2^2$. -/
theorem IsZeroOneValued.cubeLpNorm_two_fknBalancedExt_sub_antiCoordBit_last_sq {n : ℕ}
    {f : Ω[Fin n] → ℝ} (hf : IsZeroOneValued f) :
    cubeLpNorm 2 (Papers.arxiv_2105_03246.fknBalancedExt f - antiCoordBit (Fin.last n)) ^ 2 =
      1 - cubeLpNorm 2 f ^ 2 := by
  rw [Papers.arxiv_2105_03246.cubeLpNorm_two_fknBalancedExt_sub_antiCoordBit_last_sq f,
    hf.one_sub.cubeLpNorm_two_sq_eq_cubeExpect, cubeExpect_sub, cubeExpect_const,
    hf.cubeLpNorm_two_sq_eq_cubeExpect]

/-- Squared $L^2$ distance from `Papers.arxiv_2105_03246.fknBalancedExt f` to an embedded
coordinate dictator $x_i$ ($i < n$) equals $\|f - x_i\|_2^2$. -/
theorem cubeLpNorm_two_fknBalancedExt_sub_coordBit_castSucc_sq {n : ℕ} (f : Ω[Fin n] → ℝ)
    (i : Fin n) :
    cubeLpNorm 2 (fknBalancedExt f - coordBit i.castSucc) ^ 2 =
      cubeLpNorm 2 (f - coordBit i) ^ 2 := by
  rw [cubeLpNorm_two_sq, cubeLpNorm_two_sq]
  change cubeExpect (fun x ↦ (fknBalancedExt f x - coordBit i.castSucc x) ^ 2) =
    cubeExpect (fun y ↦ (f y - coordBit i y) ^ 2)
  rw [cubeExpect_fin_succ]
  simp only [fknBalancedExt_snoc_false, fknBalancedExt_snoc_true, coordBit_castSucc_snoc]
  have hpt : (fun y : Ω[Fin n] ↦ (1 - f (antipodal y) - coordBit i y) ^ 2) =
      fun y ↦ (f (antipodal y) - coordBit i (antipodal y)) ^ 2 := funext fun y ↦ by
    rw [coordBit_antipodal, antiCoordBit_def]; ring
  rw [hpt, cubeExpect_antipodal (fun y ↦ (f y - coordBit i y) ^ 2)]; ring

/-- Squared $L^2$ distance from `Papers.arxiv_2105_03246.fknBalancedExt f` to an embedded
coordinate anti-dictator $1 - x_i$ ($i < n$) equals $\|f - (1 - x_i)\|_2^2$. -/
theorem cubeLpNorm_two_fknBalancedExt_sub_antiCoordBit_castSucc_sq {n : ℕ} (f : Ω[Fin n] → ℝ)
    (i : Fin n) :
    cubeLpNorm 2 (fknBalancedExt f - antiCoordBit i.castSucc) ^ 2 =
      cubeLpNorm 2 (f - antiCoordBit i) ^ 2 := by
  rw [cubeLpNorm_two_sq, cubeLpNorm_two_sq]
  change cubeExpect (fun x ↦ (fknBalancedExt f x - antiCoordBit i.castSucc x) ^ 2) =
    cubeExpect (fun y ↦ (f y - antiCoordBit i y) ^ 2)
  rw [cubeExpect_fin_succ]
  simp only [fknBalancedExt_snoc_false, fknBalancedExt_snoc_true, antiCoordBit_castSucc_snoc]
  have hpt : (fun y : Ω[Fin n] ↦ (1 - f (antipodal y) - antiCoordBit i y) ^ 2) =
      fun y ↦ (f (antipodal y) - antiCoordBit i (antipodal y)) ^ 2 := funext fun y ↦ by
    rw [antiCoordBit_antipodal, antiCoordBit_def]; ring
  rw [hpt, cubeExpect_antipodal (fun y ↦ (f y - antiCoordBit i y) ^ 2)]; ring

/-- Dictator reduction: proximity of `Papers.arxiv_2105_03246.fknBalancedExt f` to `coordBit k`
yields either small `cubeLpNorm 2 f ^ 2` (when `k = Fin.last n`) or proximity of `f` to
`coordBit i`. -/
theorem cubeLpNorm_two_sq_or_exists_sub_coordBit_le {n : ℕ} (f : Ω[Fin n] → ℝ) {B : ℝ}
    (k : Fin (n + 1)) (hk : cubeLpNorm 2 (fknBalancedExt f - coordBit k) ^ 2 ≤ B) :
    cubeLpNorm 2 f ^ 2 ≤ B ∨ ∃ i : Fin n, cubeLpNorm 2 (f - coordBit i) ^ 2 ≤ B :=
  Fin.lastCases
    (fun hlast ↦ Or.inl (by rwa [cubeLpNorm_two_fknBalancedExt_sub_coordBit_last_sq] at hlast))
    (fun i hi ↦ Or.inr ⟨i, by rwa [cubeLpNorm_two_fknBalancedExt_sub_coordBit_castSucc_sq] at hi⟩)
    k hk

/-- Anti-dictator reduction for $\{0, 1\}$-valued $f$: proximity of
`Papers.arxiv_2105_03246.fknBalancedExt f` to `antiCoordBit k` yields either
`1 - B ≤ cubeLpNorm 2 f ^ 2` (when `k = Fin.last n`) or proximity of `f` to `antiCoordBit i`. -/
theorem IsZeroOneValued.one_sub_cubeLpNorm_two_sq_or_exists_sub_antiCoordBit_le {n : ℕ}
    {f : Ω[Fin n] → ℝ} (hf : IsZeroOneValued f) {B : ℝ} (k : Fin (n + 1))
    (hk : cubeLpNorm 2 (Papers.arxiv_2105_03246.fknBalancedExt f - antiCoordBit k) ^ 2 ≤ B) :
    1 - B ≤ cubeLpNorm 2 f ^ 2 ∨ ∃ i : Fin n, cubeLpNorm 2 (f - antiCoordBit i) ^ 2 ≤ B :=
  Fin.lastCases
    (fun hlast ↦ Or.inl (by
      rw [hf.cubeLpNorm_two_fknBalancedExt_sub_antiCoordBit_last_sq] at hlast; linarith))
    (fun i hi ↦ Or.inr ⟨i, by
      rwa [cubeLpNorm_two_fknBalancedExt_sub_antiCoordBit_castSucc_sq] at hi⟩)
    k hk

end BalancedExtension

end Papers.arxiv_2105_03246
