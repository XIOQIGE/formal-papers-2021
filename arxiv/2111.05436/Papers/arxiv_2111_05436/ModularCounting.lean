module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luca Notarnicola, Gabor Wiese, "The Hidden Lattice Problem", arXiv:2111.05436 (v1),
https://arxiv.org/abs/2111.05436. Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2111_05436.Algorithms

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.GroupTheory.Coset.Card
import Mathlib.NumberTheory.ZetaValues

/-!
# Modular Orthogonality Counting, Euclidean Lattice-Ball Bounds, and Thresholds

Theoretical counting estimates for cyclic modular congruences `(ℤ a)^{⊥_N}` and `(ℤ a)_N` over
`a ∈ (ℤ / N ℤ)^n`, integer lattice-point bounds in closed Euclidean balls, Banaszczyk-dual upper
bounds, and logarithmic parameter implications under standard Lean axioms:

* **Modular dot-product kernel cardinality**: greatest common divisor
  `Papers.«arxiv-2111.05436».vecNatGcd` (`\gcd(t, N)`) and exact kernel count
  `Papers.«arxiv-2111.05436».card_ortho_zmod_eq`.
* **Nonzero integer points in Euclidean balls**: set carrier
  `Papers.«arxiv-2111.05436».nonzeroIntBall`, finite carrier
  `Papers.«arxiv-2111.05436».nonzeroIntBallFinset`, `(3 R)^n` bound
  `Papers.«arxiv-2111.05436».card_nonzeroIntBallFinset_le_three_pow`, and sharpened
  `(\sqrt{6} R)^n` bound `Papers.«arxiv-2111.05436».card_nonzeroIntBallFinset_le_sqrt_six_pow`
  for `n ≥ 3`.
* **Probabilistic lower bounds for `\lambda_1((ℤ a)^{⊥_N})` and dual upper bounds for
  `\lambda_n((ℤ a)_N)`**: `Papers.«arxiv-2111.05436».kEps`,
  `Papers.«arxiv-2111.05436».kEpsSharp`, `Papers.«arxiv-2111.05436».card_lambda1_gt_kEps_ge`,
  `Papers.«arxiv-2111.05436».card_lambda1_gt_kEpsSharp_ge`, `Papers.«arxiv-2111.05436».ellEps`,
  `Papers.«arxiv-2111.05436».lambdan_congruence_lt_ellEps_of_kEps_lt`, and
  `Papers.«arxiv-2111.05436».card_lambdan_congruence_lt_ellEps_ge`.
* **Logarithmic threshold implications**:
  `Papers.«arxiv-2111.05436».step3_algoI_bound_of_log`,
  `Papers.«arxiv-2111.05436».step3_algoI_bound_of_logb`,
  `Papers.«arxiv-2111.05436».step3_algoII_bound_of_log`, and
  `Papers.«arxiv-2111.05436».step3_algoII_bound_of_logb`.

## Main declarations

* `Papers.«arxiv-2111.05436».vecNatGcd`, `Papers.«arxiv-2111.05436».card_ortho_zmod_eq`.
* `Papers.«arxiv-2111.05436».nonzeroIntBall`, `Papers.«arxiv-2111.05436».nonzeroIntBallFinset`,
  `Papers.«arxiv-2111.05436».nonzeroIntBallFinset_eq_empty_of_lt_one`,
  `Papers.«arxiv-2111.05436».card_nonzeroIntBallFinset_le_three_pow`,
  `Papers.«arxiv-2111.05436».card_nonzeroIntBallFinset_le_sqrt_six_pow`.
* `Papers.«arxiv-2111.05436».kEps`, `Papers.«arxiv-2111.05436».kEpsSharp`,
  `Papers.«arxiv-2111.05436».card_lambda1_gt_kEps_ge`,
  `Papers.«arxiv-2111.05436».card_lambda1_gt_kEpsSharp_ge`,
  `Papers.«arxiv-2111.05436».ellEps`, `Papers.«arxiv-2111.05436».kEps_mul_ellEps`,
  `Papers.«arxiv-2111.05436».lambdan_congruence_lt_ellEps_of_kEps_lt`,
  `Papers.«arxiv-2111.05436».card_lambdan_congruence_lt_ellEps_ge`.
* `Papers.«arxiv-2111.05436».step3_algoI_bound_of_log`,
  `Papers.«arxiv-2111.05436».step3_algoI_bound_of_logb`,
  `Papers.«arxiv-2111.05436».step3_algoII_bound_of_log`,
  `Papers.«arxiv-2111.05436».step3_algoII_bound_of_logb`.

## Source correspondence

Source file: `hidden_lattice.tex` (`arXiv:2111.05436v1`):
`\label{s:counting}`, `\label{sss:Step1}`, `\label{lem:count_ortho_modN}`,
`\label{lem:lower_bound_lambda1}`, `\label{sss:proof_main_theorem}`, `\label{eq:condition_main}`,
`\label{eq:main_proof}`, `\label{sss:Step1_II}`, `\label{lem:upper_bound_lambdan}`,
`\label{sss:proof_main_theorem_II}`, `\label{eq:condition_main_II}`, `\label{eq:main_proof_II}`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2111_05436

/-! ### Vector GCD and modular orthogonality counting -/

/-- Greatest common divisor `\gcd(t_1, \dots, t_n, N)` of the coordinates of an integer vector
`t : Fin n → ℤ` together with a modulus `N : ℕ`. -/
def vecNatGcd {n : ℕ} (t : Fin n → ℤ) (N : ℕ) : ℕ :=
  Finset.univ.fold Nat.gcd N (fun i ↦ (t i).natAbs)

/-- Unfolded definition of `vecNatGcd`. -/
lemma vecNatGcd_def {n : ℕ} (t : Fin n → ℤ) (N : ℕ) :
    vecNatGcd t N = Finset.univ.fold Nat.gcd N (fun i ↦ (t i).natAbs) := by rfl

private lemma dvd_fold_gcd_iff {α : Type*} (s : Finset α) (d b : ℕ) (f : α → ℕ) :
    d ∣ s.fold Nat.gcd b f ↔ d ∣ b ∧ ∀ i ∈ s, d ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha, Nat.dvd_gcd_iff, ih]
    exact ⟨fun ⟨hda, hdb, hs⟩ ↦
      ⟨hdb, fun i hi ↦ (Finset.mem_insert.mp hi).elim (fun h ↦ h ▸ hda) (hs i)⟩,
      fun ⟨hdb, hs⟩ ↦
        ⟨hs a (Finset.mem_insert_self a s), hdb, fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)⟩⟩

/-- Universal divisibility property of `vecNatGcd`. -/
theorem dvd_vecNatGcd_iff {n d N : ℕ} {t : Fin n → ℤ} :
    d ∣ vecNatGcd t N ↔ d ∣ N ∧ ∀ i : Fin n, (d : ℤ) ∣ t i := by
  rw [vecNatGcd_def, dvd_fold_gcd_iff]; simp [Int.ofNat_dvd_left]

/-- `vecNatGcd t N` divides `N`. -/
theorem vecNatGcd_dvd_right {n : ℕ} (t : Fin n → ℤ) (N : ℕ) : vecNatGcd t N ∣ N :=
  (dvd_vecNatGcd_iff.mp dvd_rfl).1

/-- `vecNatGcd t N` divides every coordinate `t i` in `ℤ`. -/
theorem vecNatGcd_dvd_coord {n : ℕ} (t : Fin n → ℤ) (N : ℕ) (i : Fin n) :
    (vecNatGcd t N : ℤ) ∣ t i :=
  (dvd_vecNatGcd_iff.mp dvd_rfl).2 i

/-- `vecNatGcd t N` is strictly positive whenever `0 < N`. -/
theorem vecNatGcd_pos {n : ℕ} (t : Fin n → ℤ) {N : ℕ} (hN : 0 < N) : 0 < vecNatGcd t N :=
  Nat.pos_of_dvd_of_pos (vecNatGcd_dvd_right t N) hN

private lemma exists_bezout_fold_gcd {α : Type*} (s : Finset α) (b : ℕ) (f : α → ℤ) :
    ∃ (u : ℤ) (c : α → ℤ),
      ((s.fold Nat.gcd b (fun i ↦ (f i).natAbs) : ℕ) : ℤ) =
        u * (b : ℤ) + ∑ i ∈ s, c i * f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, 0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨u₀, c₀, h₀⟩ := ih
    set m : ℕ := s.fold Nat.gcd b (fun i ↦ (f i).natAbs)
    set bA : ℤ := Int.gcdA (f a) (m : ℤ)
    set bB : ℤ := Int.gcdB (f a) (m : ℤ)
    have hbez : ((Nat.gcd (f a).natAbs m : ℕ) : ℤ) = f a * bA + (m : ℤ) * bB := by
      have hgcd : Nat.gcd (f a).natAbs m = Int.gcd (f a) (m : ℤ) := by simp [Int.gcd]
      rw [hgcd, ← Int.gcd_eq_gcd_ab]
    refine ⟨bB * u₀, Function.update (fun i ↦ bB * c₀ i) a bA, ?_⟩
    have hsum : ∑ x ∈ s, Function.update (fun i ↦ bB * c₀ i) a bA x * f x =
        ∑ x ∈ s, bB * c₀ x * f x :=
      Finset.sum_congr rfl fun x hx ↦ by
        have hxa : x ≠ a := fun h ↦ ha (h ▸ hx)
        simp [Function.update_of_ne hxa]
    rw [Finset.fold_insert ha, hbez, h₀, Finset.sum_insert ha, Function.update_self, hsum,
      add_mul, Finset.sum_mul]
    have hsum2 : ∑ x ∈ s, c₀ x * f x * bB = ∑ x ∈ s, bB * c₀ x * f x :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum2]; ring

private lemma vecNatGcd_div_eq_one {n N : ℕ} (hN : 0 < N) (t : Fin n → ℤ) :
    vecNatGcd (fun i ↦ t i / (vecNatGcd t N : ℤ)) (N / vecNatGcd t N) = 1 := by
  set d := vecNatGcd t N
  have hd_pos : 0 < d := vecNatGcd_pos t hN
  set g := vecNatGcd (fun i ↦ t i / (d : ℤ)) (N / d)
  have hdg_dvd_d : d * g ∣ d := dvd_vecNatGcd_iff.mpr
    ⟨by rw [← Nat.mul_div_cancel' (vecNatGcd_dvd_right t N)]
        exact Nat.mul_dvd_mul_left d (vecNatGcd_dvd_right _ _),
     fun i ↦ by
        rw [Nat.cast_mul, ← Int.mul_ediv_cancel' (vecNatGcd_dvd_coord t N i)]
        exact mul_dvd_mul_left (d : ℤ) (vecNatGcd_dvd_coord _ _ i)⟩
  exact Nat.eq_one_of_dvd_one ((Nat.mul_dvd_mul_iff_left hd_pos).mp (by simpa using hdg_dvd_d))

/-- Cardinality of the modular orthogonal complement of a nonzero integer vector `t ∈ ℤ^n` in
`(ℤ / N ℤ)^n`: `# {a ∈ (ℤ / N ℤ)^n | ⟨a, t⟩ ≡ 0 (mod N)} = gcd(t, N) * N^(n - 1)`. -/
theorem card_ortho_zmod_eq {n N : ℕ} [NeZero N] {t : Fin n → ℤ} (ht : t ≠ 0) :
    (Finset.univ.filter (fun a : Fin n → ZMod N ↦ a ⬝ᵥ intPiMod N n t = 0)).card =
      vecNatGcd t N * N ^ (n - 1) := by
  have hN : 0 < N := NeZero.pos N
  have hn : 0 < n := by
    by_contra h0; obtain rfl : n = 0 := by omega
    exact ht (Subsingleton.elim _ _)
  set d := vecNatGcd t N
  have hd_pos : 0 < d := vecNatGcd_pos t hN
  set q := N / d
  have hdq : d * q = N := Nat.mul_div_cancel' (vecNatGcd_dvd_right t N)
  have hq_pos : 0 < q := by
    by_contra hq0
    have hq_eq : q = 0 := Nat.eq_zero_of_not_pos hq0
    rw [hq_eq, mul_zero] at hdq
    omega
  have : NeZero q := ⟨hq_pos.ne'⟩
  have hq_dvd_N : q ∣ N := ⟨d, by rw [← hdq, mul_comm]⟩
  set t' : Fin n → ℤ := fun i ↦ t i / (d : ℤ)
  have ht_eq : ∀ i : Fin n, t i = (d : ℤ) * t' i := fun i ↦
    (Int.mul_ediv_cancel' (vecNatGcd_dvd_coord t N i)).symm
  let castH := ZMod.castHom hq_dvd_N (ZMod q)
  let proj : (Fin n → ZMod N) →+ (Fin n → ZMod q) :=
    { toFun := fun a i ↦ castH (a i)
      map_zero' := by ext i; exact map_zero castH
      map_add' := fun a b ↦ by ext i; exact map_add castH (a i) (b i) }
  let dotHom : (Fin n → ZMod q) →+ ZMod q :=
    { toFun := fun b ↦ b ⬝ᵥ intPiMod q n t'
      map_zero' := zero_dotProduct _
      map_add' := fun a b ↦ add_dotProduct a b _ }
  let ψ : (Fin n → ZMod N) →+ ZMod q := dotHom.comp proj
  have hproj_surj : Function.Surjective proj := fun b ↦
    ⟨fun i ↦ (ZMod.castHom_surjective hq_dvd_N (b i)).choose,
      funext fun i ↦ (ZMod.castHom_surjective hq_dvd_N (b i)).choose_spec⟩
  have hdot_surj : Function.Surjective dotHom := fun z ↦ by
    obtain ⟨u, c, hbez⟩ := exists_bezout_fold_gcd Finset.univ q t'
    rw [← vecNatGcd_def, vecNatGcd_div_eq_one hN t, Nat.cast_one] at hbez
    have hcast := congrArg (Int.cast : ℤ → ZMod q) hbez
    have hone : intPiMod q n c ⬝ᵥ intPiMod q n t' = (1 : ZMod q) := by
      simpa [dotProduct, intPiMod_apply] using hcast.symm
    refine ⟨fun i ↦ z * intPiMod q n c i, ?_⟩
    change (fun i ↦ z * intPiMod q n c i) ⬝ᵥ intPiMod q n t' = z
    have hmul : (fun i ↦ z * intPiMod q n c i) ⬝ᵥ intPiMod q n t' =
        z * (intPiMod q n c ⬝ᵥ intPiMod q n t') := by
      simp [dotProduct, Finset.mul_sum, mul_assoc]
    rw [hmul, hone, mul_one]
  have hψ_surj : Function.Surjective ψ := hdot_surj.comp hproj_surj
  have hker_iff : ∀ a : Fin n → ZMod N, a ⬝ᵥ intPiMod N n t = 0 ↔ a ∈ ψ.ker := fun a ↦ by
    rw [AddMonoidHom.mem_ker]
    change a ⬝ᵥ intPiMod N n t = 0 ↔ proj a ⬝ᵥ intPiMod q n t' = 0
    have haN : a = fun i ↦ (((a i).val : ℤ) : ZMod N) := by ext i; simp
    have haq : proj a = fun i ↦ (((a i).val : ℤ) : ZMod q) := by
      ext i
      change castH (a i) = (((a i).val : ℤ) : ZMod q)
      rw [← ZMod.natCast_zmod_val (a i), map_natCast]
      simp
    have lhs_eq : a ⬝ᵥ intPiMod N n t = ((∑ i : Fin n, ((a i).val : ℤ) * t i : ℤ) : ZMod N) := by
      conv_lhs => rw [haN]
      simp [dotProduct, intPiMod_apply]
    have rhs_eq : proj a ⬝ᵥ intPiMod q n t' =
        ((∑ i : Fin n, ((a i).val : ℤ) * t' i : ℤ) : ZMod q) := by
      conv_lhs => rw [haq]
      simp [dotProduct, intPiMod_apply]
    rw [lhs_eq, rhs_eq, ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hsum_d : (∑ i : Fin n, ((a i).val : ℤ) * t i) =
        (d : ℤ) * ∑ i : Fin n, ((a i).val : ℤ) * t' i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [ht_eq i]; ring
    rw [hsum_d, show (N : ℤ) = (d : ℤ) * (q : ℤ) by exact_mod_cast hdq.symm]
    exact mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr hd_pos.ne')
  have hcard_filter :
      (Finset.univ.filter (fun a : Fin n → ZMod N ↦ a ⬝ᵥ intPiMod N n t = 0)).card =
        Fintype.card ψ.ker := by
    change (Finset.univ.filter (fun a : Fin n → ZMod N ↦ a ⬝ᵥ intPiMod N n t = 0)).card =
      Fintype.card {a : Fin n → ZMod N // a ∈ ψ.ker}
    rw [Fintype.card_subtype]
    congr 1; ext a; simp [hker_iff]
  have hlagrange : Fintype.card ψ.ker * q = N ^ n := by
    have hidx : ψ.ker.index = Nat.card (ZMod q) := by
      rw [AddSubgroup.index_eq_card]
      exact Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective ψ hψ_surj).toEquiv
    have hmul := AddSubgroup.card_mul_index ψ.ker
    rw [hidx] at hmul
    simp only [Nat.card_eq_fintype_card, ZMod.card, Fintype.card_fun, Fintype.card_fin] at hmul
    exact hmul
  rw [hcard_filter]
  have hrhs_mul : (d * N ^ (n - 1)) * q = N ^ n := by
    calc (d * N ^ (n - 1)) * q = (d * q) * N ^ (n - 1) := by ring
      _ = N ^ (1 + (n - 1)) := by rw [hdq, pow_add, pow_one]
      _ = N ^ n := by rw [Nat.add_sub_of_le hn]
  exact Nat.mul_right_cancel hq_pos (hlagrange.trans hrhs_mul.symm)

/-! ### Nonzero integer points in closed Euclidean balls -/

/-- Set of nonzero integer tuples `t ∈ ℤ^n \ {0}` of Euclidean norm at most `R`. -/
def nonzeroIntBall (n : ℕ) (R : ℝ) : Set (Fin n → ℤ) :=
  {t | t ≠ 0 ∧ ‖intToEuclid t‖ ≤ R}

/-- Unfolded definition of `nonzeroIntBall`. -/
lemma nonzeroIntBall_def (n : ℕ) (R : ℝ) :
    nonzeroIntBall n R = {t | t ≠ 0 ∧ ‖intToEuclid t‖ ≤ R} := by rfl

/-- Membership characterization for `nonzeroIntBall`. -/
@[simp, grind =]
lemma mem_nonzeroIntBall_iff {n : ℕ} {R : ℝ} {t : Fin n → ℤ} :
    t ∈ nonzeroIntBall n R ↔ t ≠ 0 ∧ ‖intToEuclid t‖ ≤ R := by rfl

/-- Finite set of nonzero integer tuples `t ∈ ℤ^n \ {0}` of Euclidean norm at most `R`. -/
noncomputable def nonzeroIntBallFinset (n : ℕ) (R : ℝ) : Finset (Fin n → ℤ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-⌊R⌋) ⌊R⌋).filter
    fun t ↦ t ≠ 0 ∧ ‖intToEuclid t‖ ≤ R

/-- Unfolded definition of `nonzeroIntBallFinset`. -/
lemma nonzeroIntBallFinset_def (n : ℕ) (R : ℝ) :
    nonzeroIntBallFinset n R =
      (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-⌊R⌋) ⌊R⌋).filter
        fun t ↦ t ≠ 0 ∧ ‖intToEuclid t‖ ≤ R := by rfl

private lemma abs_coord_le_norm_intToEuclid {n : ℕ} (t : Fin n → ℤ) (i : Fin n) :
    |(t i : ℝ)| ≤ ‖intToEuclid t‖ := by
  have hsq : |(t i : ℝ)| ^ 2 ≤ ‖intToEuclid t‖ ^ 2 := by
    rw [sq_abs, norm_sq_intToEuclid]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (t j : ℝ)) (Finset.mem_univ i)
  nlinarith [abs_nonneg (t i : ℝ), norm_nonneg (intToEuclid t)]

/-- Membership in `nonzeroIntBallFinset n R` is equivalent to `t ≠ 0 ∧ ‖intToEuclid t‖ ≤ R`. -/
@[simp, grind =]
theorem mem_nonzeroIntBallFinset_iff {n : ℕ} {R : ℝ} {t : Fin n → ℤ} :
    t ∈ nonzeroIntBallFinset n R ↔ t ≠ 0 ∧ ‖intToEuclid t‖ ≤ R := by
  rw [nonzeroIntBallFinset_def, Finset.mem_filter]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ?_, h⟩⟩
  obtain ⟨hneg, hpos⟩ := abs_le.mp ((abs_coord_le_norm_intToEuclid t i).trans h.2)
  refine ⟨?_, Int.le_floor.mpr hpos⟩
  have hfl : -t i ≤ ⌊R⌋ := Int.le_floor.mpr (by push_cast; linarith)
  omega

/-- Coercion of `nonzeroIntBallFinset n R` to `Set` equals `nonzeroIntBall n R`. -/
@[simp]
theorem coe_nonzeroIntBallFinset (n : ℕ) (R : ℝ) :
    (nonzeroIntBallFinset n R : Set (Fin n → ℤ)) = nonzeroIntBall n R := by
  ext t; simp

/-- For `R < 1`, there are no nonzero integer points of Euclidean norm at most `R`. -/
theorem nonzeroIntBallFinset_eq_empty_of_lt_one {n : ℕ} {R : ℝ} (hR : R < 1) :
    nonzeroIntBallFinset n R = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro t ht
  rw [mem_nonzeroIntBallFinset_iff] at ht
  have h1 := one_le_norm_of_mem_stdEuclideanLattice (intToEuclid_mem_stdEuclideanLattice t)
    (intToEuclid_eq_zero.not.mpr ht.1)
  linarith

private lemma card_nonzeroIntBallFinset_le_two_mul_add_one_pow (n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ((nonzeroIntBallFinset n R).card : ℝ) ≤ (2 * R + 1) ^ n := by
  have hcard_nat : (nonzeroIntBallFinset n R).card ≤ (Finset.Icc (-⌊R⌋) ⌊R⌋).card ^ n := by
    calc (nonzeroIntBallFinset n R).card
        ≤ (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-⌊R⌋) ⌊R⌋).card :=
          Finset.card_le_card (nonzeroIntBallFinset_def n R ▸ Finset.filter_subset _ _)
      _ = (Finset.Icc (-⌊R⌋) ⌊R⌋).card ^ n := by
          rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hfl_nonneg : 0 ≤ ⌊R⌋ := Int.floor_nonneg.mpr hR
  have hbox_le : ((Finset.Icc (-⌊R⌋) ⌊R⌋).card : ℝ) ≤ 2 * R + 1 := by
    rw [Int.card_Icc]
    have hcast : (((⌊R⌋ + 1 - -⌊R⌋).toNat : ℕ) : ℝ) = ((⌊R⌋ + 1 - -⌊R⌋ : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega)
    rw [hcast]; push_cast; linarith [Int.floor_le R]
  exact (Nat.cast_le.mpr hcard_nat).trans (by
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hbox_le n)

/-- Elementary bounding-box upper bound `#(B_n(0, R) ∩ ℤ^n \ {0}) ≤ (3 R)^n` for `0 ≤ R`. -/
theorem card_nonzeroIntBallFinset_le_three_pow (n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ((nonzeroIntBallFinset n R).card : ℝ) ≤ (3 * R) ^ n := by
  rcases lt_or_ge R 1 with hlt | hge
  · rw [nonzeroIntBallFinset_eq_empty_of_lt_one hlt]
    simp only [Finset.card_empty, Nat.cast_zero]; positivity
  · exact (card_nonzeroIntBallFinset_le_two_mul_add_one_pow n hR).trans
      (pow_le_pow_left₀ (by positivity) (by linarith) n)

private lemma eq_piSingle_of_sum_sq_eq_mul_sq {n : ℕ} {t : Fin n → ℤ} {c : ℤ}
    {j : Fin n} (hj : c ^ 2 ≤ t j ^ 2) (hsum : ∑ i : Fin n, t i ^ 2 ≤ c ^ 2) :
    t = Pi.single j c ∨ t = Pi.single j (-c) := by
  have hzero : ∀ k : Fin n, k ≠ j → t k = 0 := fun k hkj ↦ by
    have hpair : t j ^ 2 + t k ^ 2 ≤ ∑ i : Fin n, t i ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      have hk_le := Finset.single_le_sum (fun i _ ↦ sq_nonneg (t i))
        (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)
      linarith
    exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
  have htj_sq : t j ^ 2 = c ^ 2 := le_antisymm
    ((Finset.single_le_sum (fun i _ ↦ sq_nonneg (t i)) (Finset.mem_univ j)).trans hsum) hj
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp htj_sq with hpos | hneg
  · left; ext k
    rcases eq_or_ne k j with rfl | hkj
    · simp [hpos]
    · simp [Pi.single_eq_of_ne hkj, hzero k hkj]
  · right; ext k
    rcases eq_or_ne k j with rfl | hkj
    · simp [hneg]
    · simp [Pi.single_eq_of_ne hkj, hzero k hkj]

private lemma two_mul_nat_sq_le_six_pow {n : ℕ} (hn : 3 ≤ n) :
    (2 * (n : ℝ)) ^ 2 ≤ (6 : ℝ) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk_real : (3 : ℝ) ≤ k := by exact_mod_cast hk
    have hstep : (2 * ((k + 1 : ℕ) : ℝ)) ^ 2 ≤ 6 * (2 * (k : ℝ)) ^ 2 := by push_cast; nlinarith
    rw [pow_succ' (6 : ℝ) k]; linarith

private lemma three_pow_sub_one_add_two_mul_sq_le_twelve_pow {n : ℕ} (hn : 3 ≤ n) :
    ((3 : ℝ) ^ n - 1 + 2 * (n : ℝ)) ^ 2 ≤ (12 : ℝ) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk_real : (3 : ℝ) ≤ k := by exact_mod_cast hk
    have hpos3 : (1 : ℝ) ≤ (3 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
    have hlin : (3 : ℝ) ^ (k + 1) - 1 + 2 * ((k + 1 : ℕ) : ℝ) ≤
        3 * ((3 : ℝ) ^ k - 1 + 2 * (k : ℝ)) := by
      push_cast; rw [pow_succ' (3 : ℝ) k]; linarith
    have hnonneg : 0 ≤ (3 : ℝ) ^ (k + 1) - 1 + 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h12 : (0 : ℝ) ≤ (12 : ℝ) ^ k := by positivity
    rw [pow_succ' (12 : ℝ) k]; nlinarith

/-- Sharpened upper bound `#(B_n(0, R) ∩ ℤ^n \ {0}) ≤ (\sqrt{6} R)^n` for `3 ≤ n` and `0 ≤ R`. -/
theorem card_nonzeroIntBallFinset_le_sqrt_six_pow {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR : 0 ≤ R) :
    ((nonzeroIntBallFinset n R).card : ℝ) ≤ (Real.sqrt 6 * R) ^ n := by
  rcases lt_or_ge R 1 with hR1 | hR1
  · rw [nonzeroIntBallFinset_eq_empty_of_lt_one hR1]
    simp only [Finset.card_empty, Nat.cast_zero]; positivity
  rcases lt_or_ge R (Real.sqrt 2) with hR2 | hR2
  · have hsub : nonzeroIntBallFinset n R ⊆
        (Finset.univ.image fun j : Fin n ↦ Pi.single j (1 : ℤ)) ∪
          (Finset.univ.image fun j : Fin n ↦ Pi.single j (-1 : ℤ)) := by
      intro t ht
      rw [mem_nonzeroIntBallFinset_iff] at ht
      have hRsq : R ^ 2 < 2 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      have hle_sq : ‖intToEuclid t‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ht.2 2
      rw [norm_sq_intToEuclid] at hle_sq
      have hle_cast : ((∑ i : Fin n, t i ^ 2 : ℤ) : ℝ) ≤ R ^ 2 := by exact_mod_cast hle_sq
      have hlt_int : ∑ i : Fin n, t i ^ 2 < 2 := by exact_mod_cast hle_cast.trans_lt hRsq
      obtain ⟨j, hj⟩ : ∃ j : Fin n, t j ≠ 0 := by
        by_contra hall; push Not at hall; exact ht.1 (funext hall)
      have hj_sq : (1 : ℤ) ^ 2 ≤ t j ^ 2 := by
        have := Int.one_le_abs hj; nlinarith [sq_abs (t j)]
      rcases eq_piSingle_of_sum_sq_eq_mul_sq hj_sq (by omega) with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    have hcard_le : (nonzeroIntBallFinset n R).card ≤ 2 * n :=
      (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        ((Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans (by simp [two_mul])))
    have h2n_le : (2 * (n : ℝ)) ≤ (Real.sqrt 6) ^ n := by
      have hsq : ((Real.sqrt 6) ^ n) ^ 2 = (6 : ℝ) ^ n := by
        rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
      nlinarith [hsq ▸ two_mul_nat_sq_le_six_pow hn,
        show (0 : ℝ) ≤ 2 * (n : ℝ) by positivity, show (0 : ℝ) ≤ (Real.sqrt 6) ^ n by positivity]
    have hR_pow : (Real.sqrt 6) ^ n ≤ (Real.sqrt 6 * R) ^ n :=
      pow_le_pow_left₀ (Real.sqrt_nonneg 6) (le_mul_of_one_le_right (Real.sqrt_nonneg 6) hR1) n
    have hcast_le : ((nonzeroIntBallFinset n R).card : ℝ) ≤ 2 * (n : ℝ) := by
      exact_mod_cast hcard_le
    exact hcast_le.trans (h2n_le.trans hR_pow)
  rcases lt_or_ge R (Real.sqrt 5) with hR5 | hR5
  · let unitBox : Finset (Fin n → ℤ) :=
      (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-1 : ℤ) 1).erase 0
    have hsub : nonzeroIntBallFinset n R ⊆
        unitBox ∪ (Finset.univ.image fun j : Fin n ↦ Pi.single j (2 : ℤ)) ∪
          (Finset.univ.image fun j : Fin n ↦ Pi.single j (-2 : ℤ)) := by
      intro t ht
      rw [mem_nonzeroIntBallFinset_iff] at ht
      have hRsq : R ^ 2 < 5 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
      have hle_sq : ‖intToEuclid t‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ht.2 2
      rw [norm_sq_intToEuclid] at hle_sq
      have hle_cast : ((∑ i : Fin n, t i ^ 2 : ℤ) : ℝ) ≤ R ^ 2 := by exact_mod_cast hle_sq
      have hlt_int : ∑ i : Fin n, t i ^ 2 < 5 := by exact_mod_cast hle_cast.trans_lt hRsq
      by_cases hall : ∀ i : Fin n, |t i| ≤ 1
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_erase.mpr
          ⟨ht.1, Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr (abs_le.mp (hall i))⟩))
      · push Not at hall; obtain ⟨j, hj⟩ := hall
        have hj2 : 2 ≤ |t j| := by omega
        have hj_sq : (2 : ℤ) ^ 2 ≤ t j ^ 2 := by nlinarith [sq_abs (t j)]
        rcases eq_piSingle_of_sum_sq_eq_mul_sq hj_sq (by omega) with rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    have hcard_box : unitBox.card = 3 ^ n - 1 := by
      have h0 : (0 : Fin n → ℤ) ∈ Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-1 : ℤ) 1 := by
        rw [Fintype.mem_piFinset]; intro i; simp
      rw [Finset.card_erase_of_mem h0, Fintype.card_piFinset, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, show (Finset.Icc (-1 : ℤ) 1).card = 3 by decide]
    have hcard_le : (nonzeroIntBallFinset n R).card ≤ 3 ^ n - 1 + 2 * n := by
      calc (nonzeroIntBallFinset n R).card
          ≤ unitBox.card + (Finset.univ.image fun j : Fin n ↦ Pi.single j (2 : ℤ)).card +
              (Finset.univ.image fun j : Fin n ↦ Pi.single j (-2 : ℤ)).card :=
            (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
              (Nat.add_le_add_right (Finset.card_union_le _ _) _))
        _ ≤ (3 ^ n - 1) + Finset.univ.card + Finset.univ.card := by
            rw [hcard_box]
            exact Nat.add_le_add (Nat.add_le_add_left Finset.card_image_le _) Finset.card_image_le
        _ = 3 ^ n - 1 + 2 * n := by simp [Nat.add_assoc, two_mul]
    have hcast_card : ((3 ^ n - 1 + 2 * n : ℕ) : ℝ) = (3 : ℝ) ^ n - 1 + 2 * (n : ℝ) := by
      have h1 : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
      push_cast [h1]; ring
    have hsq12 : ((Real.sqrt 6 * Real.sqrt 2) ^ n) ^ 2 = (12 : ℝ) ^ n := by
      have hs : (Real.sqrt 6 * Real.sqrt 2) ^ 2 = 12 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
      rw [← pow_mul, Nat.mul_comm, pow_mul, hs]
    have hbound12 : (3 : ℝ) ^ n - 1 + 2 * (n : ℝ) ≤ (Real.sqrt 6 * Real.sqrt 2) ^ n := by
      have hpos3 : (1 : ℝ) ≤ (3 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      nlinarith [hsq12 ▸ three_pow_sub_one_add_two_mul_sq_le_twelve_pow hn,
        show (0 : ℝ) ≤ (Real.sqrt 6 * Real.sqrt 2) ^ n by positivity]
    exact (Nat.cast_le.mpr hcard_le).trans (hcast_card.trans_le (hbound12.trans
      (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left hR2 (Real.sqrt_nonneg 6)) n)))
  · refine (card_nonzeroIntBallFinset_le_two_mul_add_one_pow n hR).trans
      (pow_le_pow_left₀ (by positivity) ?_ n)
    have hs6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have hs5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have h2lt : 2 < Real.sqrt 6 := by nlinarith [Real.sqrt_nonneg 6]
    have hprod_sq : (Real.sqrt 6 * Real.sqrt 5) ^ 2 = 30 := by rw [mul_pow, hs6, hs5]; norm_num
    have h1_le : 1 + 2 * Real.sqrt 5 ≤ Real.sqrt 6 * Real.sqrt 5 := by
      have h4s5 : 4 * Real.sqrt 5 ≤ 9 := by nlinarith [Real.sqrt_nonneg 5]
      have hsq : (1 + 2 * Real.sqrt 5) ^ 2 ≤ (Real.sqrt 6 * Real.sqrt 5) ^ 2 := by
        rw [hprod_sq]; nlinarith [hs5, h4s5]
      nlinarith [show (0 : ℝ) ≤ Real.sqrt 6 * Real.sqrt 5 by positivity, Real.sqrt_nonneg 5]
    linarith [mul_le_mul_of_nonneg_left hR5 (by linarith : 0 ≤ Real.sqrt 6 - 2)]

/-! ### Probabilistic bounds on `\lambda_1((ℤ a)^{⊥_N})` and `\lambda_n((ℤ a)_N)` -/

private lemma rpow_one_div_pow {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : n ≠ 0) :
    (x ^ ((1 : ℝ) / n)) ^ n = x := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, one_div_mul_cancel hn_ne, Real.rpow_one]

/-- Threshold `k_ε(n, N) = (1/3) * (6 ε / π^2)^(1/n) * N^(1/n)` for `\lambda_1((ℤ a)^{⊥_N})`. -/
noncomputable def kEps (n N : ℕ) (ε : ℝ) : ℝ :=
  (1 / 3 : ℝ) * (6 * ε / Real.pi ^ 2) ^ ((1 : ℝ) / n) * (N : ℝ) ^ ((1 : ℝ) / n)

/-- Unfolded definition of `kEps`. -/
lemma kEps_def (n N : ℕ) (ε : ℝ) :
    kEps n N ε =
      (1 / 3 : ℝ) * (6 * ε / Real.pi ^ 2) ^ ((1 : ℝ) / n) * (N : ℝ) ^ ((1 : ℝ) / n) := by rfl

/-- `kEps n N ε` is strictly positive for `0 < N` and `0 < ε`. -/
theorem kEps_pos {n N : ℕ} {ε : ℝ} (hN : 0 < N) (hε : 0 < ε) : 0 < kEps n N ε := by
  rw [kEps_def]
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hfrac : 0 < 6 * ε / Real.pi ^ 2 := div_pos (by linarith) (sq_pos_of_pos Real.pi_pos)
  positivity

/-- Sharpened threshold `k_ε^♯(n, N) = (1 / \sqrt{6}) * (6 ε / π^2)^(1/n) * N^(1/n)` arising from
the `(\sqrt{6} R)^n` lattice-ball bound for `n ≥ 3`. -/
noncomputable def kEpsSharp (n N : ℕ) (ε : ℝ) : ℝ :=
  (1 / Real.sqrt 6) * (6 * ε / Real.pi ^ 2) ^ ((1 : ℝ) / n) * (N : ℝ) ^ ((1 : ℝ) / n)

/-- Unfolded definition of `kEpsSharp`. -/
lemma kEpsSharp_def (n N : ℕ) (ε : ℝ) :
    kEpsSharp n N ε =
      (1 / Real.sqrt 6) * (6 * ε / Real.pi ^ 2) ^ ((1 : ℝ) / n) *
        (N : ℝ) ^ ((1 : ℝ) / n) := by rfl

/-- `kEpsSharp n N ε` is strictly positive for `0 < N` and `0 < ε`. -/
theorem kEpsSharp_pos {n N : ℕ} {ε : ℝ} (hN : 0 < N) (hε : 0 < ε) : 0 < kEpsSharp n N ε := by
  rw [kEpsSharp_def]
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hfrac : 0 < 6 * ε / Real.pi ^ 2 := div_pos (by linarith) (sq_pos_of_pos Real.pi_pos)
  positivity

/-- Monotonicity comparison `kEps n N ε ≤ kEpsSharp n N ε` for `0 ≤ ε`. -/
theorem kEps_le_kEpsSharp {n N : ℕ} {ε : ℝ} (hε : 0 ≤ ε) :
    kEps n N ε ≤ kEpsSharp n N ε := by
  rw [kEps_def, kEpsSharp_def]
  have hs6 : Real.sqrt 6 ≤ 3 := by
    have : (Real.sqrt 6) ^ 2 ≤ (3 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 6]
  have hc : (1 / 3 : ℝ) ≤ 1 / Real.sqrt 6 :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by norm_num)) hs6
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)

/-- `kEpsSharp` is strictly less than `N` when `0 < n`, `0 < N`, and `ε ∈ (0, 1)`. -/
theorem kEpsSharp_lt_natCast {n N : ℕ} {ε : ℝ} (hn : 0 < n) (hN : 0 < N)
    (hε : 0 < ε) (hε1 : ε < 1) :
    kEpsSharp n N ε < N := by
  rw [kEpsSharp_def]
  have hpi_sq : 6 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hfrac_pos : 0 < 6 * ε / Real.pi ^ 2 := div_pos (by linarith) (by positivity)
  have hr1 : (6 * ε / Real.pi ^ 2) ^ ((1 : ℝ) / n) < 1 :=
    Real.rpow_lt_one hfrac_pos.le ((div_lt_one (by positivity)).mpr (by linarith))
      (div_pos one_pos (Nat.cast_pos.mpr hn))
  have hr2 : (N : ℝ) ^ ((1 : ℝ) / n) ≤ N := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN : (1 : ℝ) ≤ N)
      (div_le_one_of_le₀ (show (1 : ℝ) ≤ n by exact_mod_cast hn) (Nat.cast_nonneg n))
  have hc_lt : (1 / Real.sqrt 6 : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by
    have : (1 : ℝ) ^ 2 < (Real.sqrt 6) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 6])
  have hr2_pos : 0 < (N : ℝ) ^ ((1 : ℝ) / n) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _
  have hs6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hprod_lt : (1 / Real.sqrt 6) * (6 * ε / Real.pi ^ 2) ^ ((1 : ℝ) / n) < 1 := by
    nlinarith [Real.rpow_pos_of_pos hfrac_pos ((1 : ℝ) / n)]
  linarith [mul_lt_mul_of_pos_right hprod_lt hr2_pos]

private lemma card_lambda1_gt_ge_of_ball_bound {n N : ℕ} [NeZero N] (hn : 3 ≤ n)
    {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (hball : ∀ r : ℝ, 0 ≤ r → ((nonzeroIntBallFinset n r).card : ℝ) ≤ (C * r) ^ n)
    (hR_lt_N : (1 / C) * (6 * ε / Real.pi ^ 2) ^ ((1 : ℝ) / n) * (N : ℝ) ^ ((1 : ℝ) / n) < N) :
    let R := (1 / C) * (6 * ε / Real.pi ^ 2) ^ ((1 : ℝ) / n) * (N : ℝ) ^ ((1 : ℝ) / n)
    1 - ε ≤
      (1 / (N : ℝ) ^ n) *
        ((Finset.univ.filter (fun a : Fin n → ZMod N ↦
          R < ZLattice.sublatticeSuccessiveMin
            (modSubgroupOrthoLattice N (Submodule.span ℤ {a}))
            ⟨0, by rw [finrank_modSubgroupOrthoLattice (NeZero.ne N)]; omega⟩)).card : ℝ) := by
  intro R
  have hN : 0 < N := NeZero.pos N
  have hR_nonneg : 0 ≤ R := by
    have hfrac : 0 ≤ 6 * ε / Real.pi ^ 2 := by positivity
    exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hfrac _))
      (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  let bad : Finset (Fin n → ZMod N) :=
    Finset.univ.filter (fun a : Fin n → ZMod N ↦
      ZLattice.sublatticeSuccessiveMin
        (modSubgroupOrthoLattice N (Submodule.span ℤ {a}))
        ⟨0, by rw [finrank_modSubgroupOrthoLattice (NeZero.ne N)]; omega⟩ ≤ R)
  have hbad_sub : bad ⊆
      (nonzeroIntBallFinset n R).biUnion (fun t ↦
        Finset.univ.filter (fun a : Fin n → ZMod N ↦ a ⬝ᵥ intPiMod N n t = 0)) := by
    intro a ha
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    set Λa := modSubgroupOrthoLattice N (Submodule.span ℤ {a})
    obtain ⟨v, _, hv⟩ := ZLattice.exists_linearIndependent_norm_eq_sublatticeSuccessiveMin Λa
    let idx0 : Fin (Module.finrank ℤ Λa) :=
      ⟨0, by rw [finrank_modSubgroupOrthoLattice (NeZero.ne N)]; omega⟩
    have hv_ne : v idx0 ≠ 0 := norm_pos_iff.mp
      ((hv idx0).2.symm ▸ ZLattice.sublatticeSuccessiveMin_pos Λa idx0)
    obtain ⟨hv_std, hv_ortho⟩ := mem_modSubgroupOrthoLattice_iff.mp (hv idx0).1
    obtain ⟨t, ht_eq⟩ := mem_stdEuclideanLattice_iff_exists_intToEuclid.mp hv_std
    have ht_ne : t ≠ 0 := fun h0 ↦ hv_ne (by rw [← ht_eq, h0, intToEuclid_zero])
    have ht_norm : ‖intToEuclid t‖ ≤ R := by rw [ht_eq, (hv idx0).2]; exact ha
    have ha_ortho : a ⬝ᵥ intPiMod N n t = 0 := by
      have hu := hv_ortho a (Submodule.mem_span_singleton_self a)
      have hsub_eq : (⟨v idx0, hv_std⟩ : ZLattice.stdEuclideanLattice n) =
          ⟨intToEuclid t, intToEuclid_mem_stdEuclideanLattice t⟩ := Subtype.ext ht_eq.symm
      rw [hsub_eq, piMod_intToEuclid, dotProduct_comm] at hu
      exact hu
    exact Finset.mem_biUnion.mpr ⟨t, mem_nonzeroIntBallFinset_iff.mpr ⟨ht_ne, ht_norm⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha_ortho⟩⟩
  have hmaps_proper : ∀ t ∈ nonzeroIntBallFinset n R, vecNatGcd t N ∈ N.properDivisors := by
    intro t ht
    rw [mem_nonzeroIntBallFinset_iff] at ht
    refine Nat.mem_properDivisors.mpr ⟨vecNatGcd_dvd_right t N,
      lt_of_le_of_ne (Nat.le_of_dvd hN (vecNatGcd_dvd_right t N)) fun heq ↦ ?_⟩
    obtain ⟨i, hi⟩ : ∃ i : Fin n, t i ≠ 0 := by
      by_contra hall; push Not at hall; exact ht.1 (funext hall)
    have hnat : N ≤ (t i).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hi)
        (Int.ofNat_dvd_left.mp (heq ▸ vecNatGcd_dvd_coord t N i))
    have hN_le : (N : ℝ) ≤ ((t i).natAbs : ℝ) := by exact_mod_cast hnat
    have hcast : ((t i).natAbs : ℝ) = |(t i : ℝ)| := by simp
    have habs_le : |(t i : ℝ)| ≤ R := (abs_coord_le_norm_intToEuclid t i).trans ht.2
    linarith
  have hbad_sum : (bad.card : ℝ) ≤
      ∑ d ∈ N.properDivisors,
        (((nonzeroIntBallFinset n R).filter (fun t ↦ vecNatGcd t N = d)).card : ℝ) *
          ((d : ℝ) * (N : ℝ) ^ (n - 1)) := by
    have hnat : bad.card ≤ ∑ t ∈ nonzeroIntBallFinset n R, vecNatGcd t N * N ^ (n - 1) :=
      (Finset.card_le_card hbad_sub).trans (Finset.card_biUnion_le.trans_eq
        (Finset.sum_congr rfl fun t ht ↦
          card_ortho_zmod_eq (mem_nonzeroIntBallFinset_iff.mp ht).1))
    have hfib := Finset.sum_fiberwise_of_maps_to hmaps_proper
      (fun t ↦ (vecNatGcd t N : ℝ) * (N : ℝ) ^ (n - 1))
    refine (show (bad.card : ℝ) ≤ _ by exact_mod_cast hnat).trans (hfib.symm.trans_le
      (Finset.sum_le_sum fun d _ ↦ ?_))
    have hconst : ∑ t ∈ (nonzeroIntBallFinset n R).filter (fun t ↦ vecNatGcd t N = d),
        (vecNatGcd t N : ℝ) * (N : ℝ) ^ (n - 1) =
      ∑ _t ∈ (nonzeroIntBallFinset n R).filter (fun t ↦ vecNatGcd t N = d),
        (d : ℝ) * (N : ℝ) ^ (n - 1) :=
      Finset.sum_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  have hfiber_le : ∀ d ∈ N.properDivisors,
      (((nonzeroIntBallFinset n R).filter (fun t ↦ vecNatGcd t N = d)).card : ℝ) ≤
        (C * (R / (d : ℝ))) ^ n := by
    intro d hd
    have hd_real : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_mem_properDivisors hd)
    let scaleDiv : (Fin n → ℤ) → (Fin n → ℤ) := fun t i ↦ t i / (d : ℤ)
    have hinj : Set.InjOn scaleDiv
        (((nonzeroIntBallFinset n R).filter (fun t ↦ vecNatGcd t N = d) : Finset _) : Set _) := by
      intro t₁ ht₁ t₂ ht₂ heq; ext i
      have h₁ := Int.mul_ediv_cancel' ((Finset.mem_filter.mp ht₁).2 ▸ vecNatGcd_dvd_coord t₁ N i)
      have h₂ := Int.mul_ediv_cancel' ((Finset.mem_filter.mp ht₂).2 ▸ vecNatGcd_dvd_coord t₂ N i)
      have h12 : t₁ i / (d : ℤ) = t₂ i / (d : ℤ) := congrFun heq i
      rw [← h₁, ← h₂, h12]
    have himg : ((nonzeroIntBallFinset n R).filter (fun t ↦ vecNatGcd t N = d)).image scaleDiv ⊆
        nonzeroIntBallFinset n (R / (d : ℝ)) := by
      intro s hs
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨ht_ball, htd⟩ := Finset.mem_filter.mp ht
      obtain ⟨ht_ne, ht_norm⟩ := mem_nonzeroIntBallFinset_iff.mp ht_ball
      have ht_smul : intToEuclid t = (d : ℝ) • intToEuclid (scaleDiv t) := by
        ext i; simp only [intToEuclid_apply, PiLp.smul_apply, smul_eq_mul]
        exact_mod_cast (Int.mul_ediv_cancel' (htd ▸ vecNatGcd_dvd_coord t N i)).symm
      rw [mem_nonzeroIntBallFinset_iff]
      refine ⟨fun hs0 ↦ ht_ne (intToEuclid_injective ?_), ?_⟩
      · rw [ht_smul, hs0, intToEuclid_zero, smul_zero]
      · rw [ht_smul, norm_smul, Real.norm_of_nonneg hd_real.le] at ht_norm
        exact (le_div_iff₀' hd_real).mpr ht_norm
    have hcard_nat := Finset.card_image_of_injOn hinj ▸ Finset.card_le_card himg
    exact (Nat.cast_le.mpr hcard_nat).trans
      (hball (R / (d : ℝ)) (div_nonneg hR_nonneg hd_real.le))
  have hzeta_sub : ∑ d ∈ N.properDivisors, (1 : ℝ) / (d : ℝ) ^ 2 ≤ Real.pi ^ 2 / 6 :=
    hasSum_zeta_two.tsum_eq ▸
      Summable.sum_le_tsum N.properDivisors (fun _ _ ↦ by positivity) hasSum_zeta_two.summable
  have hbad_bound : (bad.card : ℝ) ≤ (C * R) ^ n * (N : ℝ) ^ (n - 1) * (Real.pi ^ 2 / 6) := by
    calc (bad.card : ℝ)
        ≤ ∑ d ∈ N.properDivisors, (C * (R / (d : ℝ))) ^ n * ((d : ℝ) * (N : ℝ) ^ (n - 1)) :=
          hbad_sum.trans (Finset.sum_le_sum fun d hd ↦
            mul_le_mul_of_nonneg_right (hfiber_le d hd) (by positivity))
      _ = (C * R) ^ n * (N : ℝ) ^ (n - 1) * ∑ d ∈ N.properDivisors, (d : ℝ) / (d : ℝ) ^ n := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun d _ ↦ by rw [← mul_div_assoc, div_pow]; ring
      _ ≤ (C * R) ^ n * (N : ℝ) ^ (n - 1) * ∑ d ∈ N.properDivisors, (1 : ℝ) / (d : ℝ) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d hd ↦ ?_) (by positivity)
          have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_mem_properDivisors hd
          have hd_pos : (0 : ℝ) < d := by linarith
          have hd3 : (d : ℝ) ^ 3 ≤ (d : ℝ) ^ n := pow_le_pow_right₀ hd1 hn
          rw [div_le_div_iff₀ (pow_pos hd_pos n) (pow_pos hd_pos 2)]
          linarith [show (d : ℝ) * (d : ℝ) ^ 2 = (d : ℝ) ^ 3 by ring]
      _ ≤ (C * R) ^ n * (N : ℝ) ^ (n - 1) * (Real.pi ^ 2 / 6) :=
          mul_le_mul_of_nonneg_left hzeta_sub (by positivity)
  have hCR_pow : (C * R) ^ n = (6 * ε / Real.pi ^ 2) * (N : ℝ) := by
    have hCR : C * R = (6 * ε / Real.pi ^ 2) ^ ((1 : ℝ) / n) * (N : ℝ) ^ ((1 : ℝ) / n) := by
      dsimp [R]; field_simp
    rw [hCR, mul_pow, rpow_one_div_pow (by positivity) (by omega),
      rpow_one_div_pow (Nat.cast_nonneg N) (by omega)]
  have hbad_eps : (1 / (N : ℝ) ^ n) * (bad.card : ℝ) ≤ ε := by
    have hN_pow : (N : ℝ) ^ n = (N : ℝ) * (N : ℝ) ^ (n - 1) := by
      conv_lhs => rw [← Nat.add_sub_of_le (show 1 ≤ n by omega), pow_add, pow_one]
    have hpi_ne : Real.pi ^ 2 ≠ 0 := (sq_pos_of_pos Real.pi_pos).ne'
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hN_sub_ne : (N : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ hN_ne
    refine (mul_le_mul_of_nonneg_left hbad_bound (by positivity)).trans_eq ?_
    rw [hN_pow, hCR_pow]; field_simp
  let good : Finset (Fin n → ZMod N) :=
    Finset.univ.filter (fun a : Fin n → ZMod N ↦
      R < ZLattice.sublatticeSuccessiveMin
        (modSubgroupOrthoLattice N (Submodule.span ℤ {a}))
        ⟨0, by rw [finrank_modSubgroupOrthoLattice (NeZero.ne N)]; omega⟩)
  have hcomp : good.card + bad.card = N ^ n := by
    have hbad_eq : bad = Finset.univ.filter (fun a : Fin n → ZMod N ↦
        ¬ R < ZLattice.sublatticeSuccessiveMin
          (modSubgroupOrthoLattice N (Submodule.span ℤ {a}))
          ⟨0, by rw [finrank_modSubgroupOrthoLattice (NeZero.ne N)]; omega⟩) := by
      ext a; simp [bad, not_lt]
    rw [hbad_eq, Finset.card_filter_add_card_filter_not, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, ZMod.card N]
  have hsum_one :
      (1 / (N : ℝ) ^ n) * (good.card : ℝ) + (1 / (N : ℝ) ^ n) * (bad.card : ℝ) = 1 := by
    rw [← mul_add, show (good.card : ℝ) + (bad.card : ℝ) = (N : ℝ) ^ n by exact_mod_cast hcomp,
      one_div_mul_cancel (pow_ne_zero n (Nat.cast_ne_zero.mpr hN.ne'))]
  change 1 - ε ≤ (1 / (N : ℝ) ^ n) * (good.card : ℝ)
  linarith

/-- For `n ≥ 3`, `0 < N`, and `ε ∈ (0, 1)`, at least a `(1 - ε)`-fraction of vectors
`a ∈ (ℤ / N ℤ)^n` satisfy `kEps n N ε < \lambda_1((ℤ a)^{⊥_N})`. -/
theorem card_lambda1_gt_kEps_ge {n N : ℕ} [NeZero N] (hn : 3 ≤ n) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) :
    1 - ε ≤
      (1 / (N : ℝ) ^ n) *
        ((Finset.univ.filter (fun a : Fin n → ZMod N ↦
          kEps n N ε < ZLattice.sublatticeSuccessiveMin
            (modSubgroupOrthoLattice N (Submodule.span ℤ {a}))
            ⟨0, by rw [finrank_modSubgroupOrthoLattice (NeZero.ne N)]; omega⟩)).card : ℝ) :=
  card_lambda1_gt_ge_of_ball_bound hn (by norm_num : (0 : ℝ) < 3) hε
    (fun _ hr ↦ card_nonzeroIntBallFinset_le_three_pow n hr)
    ((kEps_le_kEpsSharp hε.le).trans_lt (kEpsSharp_lt_natCast (by omega) (NeZero.pos N) hε hε1))

/-- Sharpened probabilistic lower bound: for `n ≥ 3`, `0 < N`, and `ε ∈ (0, 1)`, at least a
`(1 - ε)`-fraction of vectors `a ∈ (ℤ / N ℤ)^n` satisfy
`kEpsSharp n N ε < \lambda_1((ℤ a)^{⊥_N})`. -/
theorem card_lambda1_gt_kEpsSharp_ge {n N : ℕ} [NeZero N] (hn : 3 ≤ n) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) :
    1 - ε ≤
      (1 / (N : ℝ) ^ n) *
        ((Finset.univ.filter (fun a : Fin n → ZMod N ↦
          kEpsSharp n N ε < ZLattice.sublatticeSuccessiveMin
            (modSubgroupOrthoLattice N (Submodule.span ℤ {a}))
            ⟨0, by rw [finrank_modSubgroupOrthoLattice (NeZero.ne N)]; omega⟩)).card : ℝ) :=
  card_lambda1_gt_ge_of_ball_bound hn (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)) hε
    (fun _ hr ↦ card_nonzeroIntBallFinset_le_sqrt_six_pow hn hr)
    (kEpsSharp_lt_natCast (by omega) (NeZero.pos N) hε hε1)

/-- Dual threshold `ℓ_ε(n, N) = 3 n (π^2 / (6 ε))^(1/n) N^(1 - 1/n)` for `\lambda_n((ℤ a)_N)`. -/
noncomputable def ellEps (n N : ℕ) (ε : ℝ) : ℝ :=
  3 * n * (Real.pi ^ 2 / (6 * ε)) ^ ((1 : ℝ) / n) * (N : ℝ) ^ (1 - (1 : ℝ) / n)

/-- Unfolded definition of `ellEps`. -/
lemma ellEps_def (n N : ℕ) (ε : ℝ) :
    ellEps n N ε =
      3 * n * (Real.pi ^ 2 / (6 * ε)) ^ ((1 : ℝ) / n) * (N : ℝ) ^ (1 - (1 : ℝ) / n) := by rfl

/-- `ellEps n N ε` is strictly positive for `0 < n`, `0 < N`, and `0 < ε`. -/
theorem ellEps_pos {n N : ℕ} {ε : ℝ} (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) :
    0 < ellEps n N ε := by
  rw [ellEps_def]
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hfrac : 0 < Real.pi ^ 2 / (6 * ε) := div_pos (sq_pos_of_pos Real.pi_pos) (by linarith)
  positivity

/-- Reciprocity identity `kEps n N ε * ellEps n N ε = n * N` for `0 < n`, `0 < N`, `0 < ε`. -/
theorem kEps_mul_ellEps {n N : ℕ} {ε : ℝ} (hn : 0 < n) (hN : 0 < N) (hε : 0 < ε) :
    kEps n N ε * ellEps n N ε = n * N := by
  have hlhs_pos : 0 < kEps n N ε * ellEps n N ε := mul_pos (kEps_pos hN hε) (ellEps_pos hn hN hε)
  have hrhs_pos : 0 < (n : ℝ) * (N : ℝ) := mul_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hN)
  rw [← pow_left_inj₀ hlhs_pos.le hrhs_pos.le hn.ne', kEps_def, ellEps_def]
  have hpi_ne : Real.pi ^ 2 ≠ 0 := (sq_pos_of_pos Real.pi_pos).ne'
  have h6e_ne : 6 * ε ≠ 0 := by linarith
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hfN : ((N : ℝ) ^ ((1 : ℝ) / n) * (N : ℝ) ^ (1 - (1 : ℝ) / n)) ^ n = (N : ℝ) ^ n := by
    rw [← Real.rpow_add hN_pos, add_sub_cancel, Real.rpow_one]
  calc
    ((1 / 3 : ℝ) * (6 * ε / Real.pi ^ 2) ^ ((1 : ℝ) / n) * (N : ℝ) ^ ((1 : ℝ) / n) *
        (3 * (n : ℝ) * (Real.pi ^ 2 / (6 * ε)) ^ ((1 : ℝ) / n) *
          (N : ℝ) ^ (1 - (1 : ℝ) / n))) ^ n
        = (n : ℝ) ^ n * ((6 * ε / Real.pi ^ 2) ^ ((1 : ℝ) / n)) ^ n *
            ((Real.pi ^ 2 / (6 * ε)) ^ ((1 : ℝ) / n)) ^ n *
            ((N : ℝ) ^ ((1 : ℝ) / n) * (N : ℝ) ^ (1 - (1 : ℝ) / n)) ^ n := by ring
    _ = (n : ℝ) ^ n * (6 * ε / Real.pi ^ 2) * (Real.pi ^ 2 / (6 * ε)) * (N : ℝ) ^ n := by
          rw [rpow_one_div_pow (by positivity) hn.ne',
            rpow_one_div_pow (by positivity) hn.ne', hfN]
    _ = ((n : ℝ) * (N : ℝ)) ^ n := by rw [mul_pow]; field_simp

private lemma sublatticeSuccessiveMin_congr_eq {m : ℕ}
    {L₁ L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hL : L₁ = L₂)
    {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (h₁ : k₁ < Module.finrank ℤ L₁) (h₂ : k₂ < Module.finrank ℤ L₂) :
    ZLattice.sublatticeSuccessiveMin L₁ ⟨k₁, h₁⟩ =
      ZLattice.sublatticeSuccessiveMin L₂ ⟨k₂, h₂⟩ := by
  subst hL; subst hk; rfl

/-- Scaled Banaszczyk transference from `kEps < \lambda_1((ℤ a)^{⊥_N})` to
`\lambda_n((ℤ a)_N) < ellEps`. -/
theorem lambdan_congruence_lt_ellEps_of_kEps_lt {n N : ℕ} [NeZero N] (hn : 0 < n)
    {ε : ℝ} (hε : 0 < ε) (a : Fin n → ZMod N)
    (hk : kEps n N ε < ZLattice.sublatticeSuccessiveMin
      (modSubgroupOrthoLattice N (Submodule.span ℤ {a}))
      ⟨0, by rw [finrank_modSubgroupOrthoLattice (NeZero.ne N)]; omega⟩) :
    ZLattice.sublatticeSuccessiveMin
        (modSubgroupCongruenceLattice N (Submodule.span ℤ {a}))
        ⟨n - 1, by rw [finrank_modSubgroupCongruenceLattice (NeZero.ne N)]; omega⟩ <
      ellEps n N ε := by
  have hNZ : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  set S : Submodule ℤ (Fin n → ZMod N) := Submodule.span ℤ {a}
  set M := modSubgroupCongruenceLattice N S
  have htrans := (transference_orthoLatticeModN_congruenceLattice hNZ M ⟨0, hn⟩).2
  rw [sublatticeSuccessiveMin_congr_eq (modSubgroupOrthoLattice_def N S).symm rfl _
        (by rw [finrank_modSubgroupOrthoLattice (NeZero.ne N)]; omega),
      sublatticeSuccessiveMin_congr_eq (congruenceLattice_modSubgroupCongruenceLattice N S)
        (Nat.sub_zero (n - 1)) _
        (by rw [finrank_modSubgroupCongruenceLattice (NeZero.ne N)]; omega),
      Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg N),
      ← kEps_mul_ellEps hn (NeZero.pos N) hε] at htrans
  nlinarith [ZLattice.sublatticeSuccessiveMin_pos M
    ⟨n - 1, by rw [finrank_modSubgroupCongruenceLattice (NeZero.ne N)]; omega⟩,
    kEps_pos (n := n) (NeZero.pos N) hε]

/-- For `n ≥ 3`, `0 < N`, and `ε ∈ (0, 1)`, at least a `(1 - ε)`-fraction of vectors
`a ∈ (ℤ / N ℤ)^n` satisfy `\lambda_n((ℤ a)_N) < ellEps n N ε`. -/
theorem card_lambdan_congruence_lt_ellEps_ge {n N : ℕ} [NeZero N] (hn : 3 ≤ n)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    1 - ε ≤
      (1 / (N : ℝ) ^ n) *
        ((Finset.univ.filter (fun a : Fin n → ZMod N ↦
          ZLattice.sublatticeSuccessiveMin
              (modSubgroupCongruenceLattice N (Submodule.span ℤ {a}))
              ⟨n - 1, by rw [finrank_modSubgroupCongruenceLattice (NeZero.ne N)]; omega⟩ <
            ellEps n N ε)).card : ℝ) := by
  refine (card_lambda1_gt_kEps_ge hn hε hε1).trans
    (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Finset.card_le_card fun a ha ↦ ?_)) (by positivity))
  rw [Finset.mem_filter] at ha ⊢
  exact ⟨ha.1, lambdan_congruence_lt_ellEps_of_kEps_lt (by omega) hε a ha.2⟩

/-! ### Logarithmic threshold implications -/

private lemma pi_sq_div_six_lt_two : Real.pi ^ 2 / 6 < 2 := by
  nlinarith [Real.pi_pos, Real.pi_lt_d2]

private lemma log_pi_sq_div_six_lt_one : Real.log (Real.pi ^ 2 / 6) < 1 := by
  rw [Real.log_lt_iff_lt_exp (div_pos (sq_pos_of_pos Real.pi_pos) (by norm_num))]
  exact pi_sq_div_six_lt_two.trans_le (by linarith [Real.add_one_le_exp (1 : ℝ)])

private lemma step3_algoI_bound_of_log_pi_sq {m n N : ℕ} {μ δ ε : ℝ}
    (hμ : 1 ≤ μ) (hn : 3 ≤ n) (hnm : n < m) (hN : 0 < N)
    (hδ : 1 / 4 < δ) (hδ1 : δ < 1) (hε : 0 < ε) (hε1 : ε < 1)
    (hcond :
      (m : ℝ) * (n : ℝ) / 2 * Real.log ((δ - 1 / 4)⁻¹) +
          (n : ℝ) * ((n : ℝ) + 1) * Real.log μ +
          (n : ℝ) * ((m : ℝ) - (n : ℝ)) / 2 * Real.log ((2 / 3 : ℝ) * ((m : ℝ) - (n : ℝ))) +
          (n : ℝ) * Real.log (3 * Real.sqrt n) + Real.log (Real.pi ^ 2 / 6) <
        Real.log ((N : ℝ) * ε)) :
    2 ≤ N ∧
      (2 ≤ m - n →
        ((δ - 1 / 4)⁻¹) ^ (((m - 1 : ℕ) : ℝ) / 2) *
            ((2 / 3 : ℝ) * (m - n : ℕ)) ^ (((m - n : ℕ) : ℝ) / 2) * μ ^ n <
          kEps n N ε / (Real.sqrt n * μ)) ∧
      (m - n = 1 →
        ((δ - 1 / 4)⁻¹) ^ (((m - 1 : ℕ) : ℝ) / 2) * μ ^ n <
          kEpsSharp n N ε / (Real.sqrt n * μ)) := by
  set c : ℝ := (δ - 1 / 4)⁻¹
  have hc_gt1 : 1 < c := (one_lt_inv₀ (by linarith)).mpr (by linarith)
  have hc_pos : 0 < c := by linarith
  have hlogc_pos : 0 < Real.log c := Real.log_pos hc_gt1
  have hlogμ_nonneg : 0 ≤ Real.log μ := Real.log_nonneg hμ
  have hpi6_pos : 0 < Real.pi ^ 2 / 6 := div_pos (sq_pos_of_pos Real.pi_pos) (by norm_num)
  have hlog_pi6_pos : 0 < Real.log (Real.pi ^ 2 / 6) :=
    Real.log_pos (by nlinarith [Real.pi_gt_three])
  have hsub_nat : ((m - n : ℕ) : ℝ) = (m : ℝ) - (n : ℝ) := Nat.cast_sub hnm.le
  have hm1_nat : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hN2 : 2 ≤ N := by
    by_contra hN_lt
    have hlog_neg : Real.log ((N : ℝ) * ε) < 0 := by
      rw [show N = 1 by omega, Nat.cast_one, one_mul]; exact Real.log_neg hε hε1
    have hmid_nonneg : 0 ≤
        (n : ℝ) * ((m : ℝ) - (n : ℝ)) / 2 * Real.log ((2 / 3 : ℝ) * ((m : ℝ) - (n : ℝ))) +
          (n : ℝ) * Real.log (3 * Real.sqrt n) := by
      rcases eq_or_ne (m - n) 1 with h1 | hne
      · have hm_sub_one : (m : ℝ) - (n : ℝ) = 1 := by rw [← hsub_nat, h1]; simp
        rw [hm_sub_one, mul_one, mul_one]
        have hhalf_log :
            (1 / 2 : ℝ) * Real.log (2 / 3 : ℝ) = Real.log (Real.sqrt (2 / 3 : ℝ)) := by
          rw [Real.log_sqrt (by positivity)]; ring
        have hcomb : (n : ℝ) / 2 * Real.log (2 / 3 : ℝ) + (n : ℝ) * Real.log (3 * Real.sqrt n) =
            (n : ℝ) * Real.log (Real.sqrt (2 / 3 : ℝ) * (3 * Real.sqrt n)) := by
          rw [show (n : ℝ) / 2 * Real.log (2 / 3 : ℝ) + (n : ℝ) * Real.log (3 * Real.sqrt n) =
              (n : ℝ) * ((1 / 2 : ℝ) * Real.log (2 / 3 : ℝ) + Real.log (3 * Real.sqrt n)) by ring,
            hhalf_log, ← Real.log_mul (by positivity) (by positivity)]
        rw [hcomb]
        have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
        have hsq : (1 : ℝ) ^ 2 ≤ (Real.sqrt (2 / 3 : ℝ) * (3 * Real.sqrt n)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          linarith
        exact mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg
          (by nlinarith [show (0 : ℝ) ≤ Real.sqrt (2 / 3 : ℝ) * (3 * Real.sqrt n) by positivity]))
      · have hge2 : (2 : ℝ) ≤ (m : ℝ) - (n : ℝ) := by
          rw [← hsub_nat]; exact_mod_cast (by omega : 2 ≤ m - n)
        have hdiff_pos : 0 < (m : ℝ) - (n : ℝ) := by linarith
        have hs1 : 1 ≤ Real.sqrt n := by
          simpa using Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ n)
        have ht1 := mul_nonneg (by positivity : 0 ≤ (n : ℝ) * ((m : ℝ) - (n : ℝ)) / 2)
          (Real.log_nonneg (by linarith : 1 ≤ (2 / 3 : ℝ) * ((m : ℝ) - (n : ℝ))))
        have ht2 := mul_nonneg (Nat.cast_nonneg n)
          (Real.log_nonneg (by linarith : 1 ≤ 3 * Real.sqrt n))
        linarith
    have ht1 : 0 < (m : ℝ) * (n : ℝ) / 2 * Real.log c := by positivity
    have ht2 : 0 ≤ (n : ℝ) * ((n : ℝ) + 1) * Real.log μ := by positivity
    linarith
  have hmain :
      c ^ (((m - 1 : ℕ) : ℝ) / 2) *
          ((2 / 3 : ℝ) * (m - n : ℕ)) ^ (((m - n : ℕ) : ℝ) / 2) * μ ^ n <
        kEps n N ε / (Real.sqrt n * μ) := by
    have hmn_pos : 0 < (2 / 3 : ℝ) * (m - n : ℕ) := by
      have : 0 < m - n := Nat.sub_pos_of_lt hnm; positivity
    have h3sn_pos : 0 < 3 * Real.sqrt n := by positivity
    have hμ_pos : 0 < μ := by linarith
    have hc_coeff : (n : ℝ) * (((m - 1 : ℕ) : ℝ) / 2) * Real.log c <
        (m : ℝ) * (n : ℝ) / 2 * Real.log c := by
      rw [hm1_nat]
      exact mul_lt_mul_of_pos_right (by nlinarith) hlogc_pos
    set A : ℝ := c ^ (((m - 1 : ℕ) : ℝ) / 2) *
      ((2 / 3 : ℝ) * (m - n : ℕ)) ^ (((m - n : ℕ) : ℝ) / 2) * μ ^ (n + 1) * (3 * Real.sqrt n)
    have hA_pos : 0 < A := by positivity
    have hlogA : Real.log (A ^ n * (Real.pi ^ 2 / 6)) =
        (n : ℝ) * (((m - 1 : ℕ) : ℝ) / 2) * Real.log c +
          (n : ℝ) * ((n : ℝ) + 1) * Real.log μ +
          (n : ℝ) * (((m - n : ℕ) : ℝ) / 2) * Real.log ((2 / 3 : ℝ) * (m - n : ℕ)) +
          (n : ℝ) * Real.log (3 * Real.sqrt n) + Real.log (Real.pi ^ 2 / 6) := by
      rw [Real.log_mul (pow_pos hA_pos n).ne' hpi6_pos.ne', Real.log_pow]
      dsimp [A]
      rw [Real.log_mul (by positivity) h3sn_pos.ne',
        Real.log_mul (by positivity) (pow_pos hμ_pos (n + 1)).ne',
        Real.log_mul (Real.rpow_pos_of_pos hc_pos _).ne' (Real.rpow_pos_of_pos hmn_pos _).ne',
        Real.log_rpow hc_pos, Real.log_rpow hmn_pos, Real.log_pow]
      push_cast; ring
    have hexp_lt : A ^ n * (Real.pi ^ 2 / 6) < (N : ℝ) * ε :=
      (Real.log_lt_log_iff (by positivity) (by positivity)).mp (by rw [hlogA, hsub_nat]; linarith)
    have h3k_pow : (3 * kEps n N ε) ^ n = (6 * ε / Real.pi ^ 2) * (N : ℝ) := by
      rw [kEps_def, show 3 * ((1 / 3 : ℝ) * (6 * ε / Real.pi ^ 2) ^ ((1 : ℝ) / n) *
          (N : ℝ) ^ ((1 : ℝ) / n)) =
          (6 * ε / Real.pi ^ 2) ^ ((1 : ℝ) / n) * (N : ℝ) ^ ((1 : ℝ) / n) by ring,
        mul_pow, rpow_one_div_pow (by positivity) (by omega),
        rpow_one_div_pow (Nat.cast_nonneg N) (by omega)]
    have hA_pow_lt : A ^ n < (3 * kEps n N ε) ^ n := by
      rw [h3k_pow]
      exact ((lt_div_iff₀ hpi6_pos).mpr hexp_lt).trans_eq (by field_simp)
    have hA_lt : A < 3 * kEps n N ε :=
      lt_of_pow_lt_pow_left₀ n (mul_pos (by norm_num) (kEps_pos hN hε)).le hA_pow_lt
    rw [lt_div_iff₀ (by positivity : 0 < Real.sqrt n * μ)]
    have hA_eq : A = 3 * (c ^ (((m - 1 : ℕ) : ℝ) / 2) *
        ((2 / 3 : ℝ) * (m - n : ℕ)) ^ (((m - n : ℕ) : ℝ) / 2) * μ ^ n * (Real.sqrt n * μ)) := by
      dsimp [A]; rw [pow_succ]; ring
    linarith
  refine ⟨hN2, fun _ ↦ hmain, fun hmn1 ↦ ?_⟩
  have h1_rpow :
      ((2 / 3 : ℝ) * (m - n : ℕ)) ^ (((m - n : ℕ) : ℝ) / 2) = Real.sqrt (2 / 3 : ℝ) := by
    rw [hmn1, Nat.cast_one, mul_one, ← Real.sqrt_eq_rpow]
  have hsharp_eq : kEps n N ε = Real.sqrt (2 / 3 : ℝ) * kEpsSharp n N ε := by
    rw [kEps_def, kEpsSharp_def]
    have hs6 : Real.sqrt 6 = Real.sqrt (2 / 3 : ℝ) * 3 := by
      have hsq : (Real.sqrt (2 / 3 : ℝ) * 3) ^ 2 = 6 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
      rw [← hsq, Real.sqrt_sq (by positivity)]
    have hcoeff : (1 / 3 : ℝ) = Real.sqrt (2 / 3 : ℝ) * (1 / Real.sqrt 6) := by
      rw [hs6]; have : Real.sqrt (2 / 3 : ℝ) ≠ 0 := by positivity
      field_simp
    rw [hcoeff]; ring
  rw [h1_rpow, hsharp_eq, mul_div_assoc] at hmain
  nlinarith [show 0 < Real.sqrt (2 / 3 : ℝ) by positivity]

/-- Natural-logarithm parameter implication for the orthogonal lattice algorithm: `2 ≤ N`, the
`(2/3)(m - n)` bound holds for `2 ≤ m - n`, and the sharpened `kEpsSharp` bound holds when
`m - n = 1`. -/
theorem step3_algoI_bound_of_log {m n N : ℕ} {μ δ ε : ℝ}
    (hμ : 1 ≤ μ) (hn : 3 ≤ n) (hnm : n < m) (hN : 0 < N)
    (hδ : 1 / 4 < δ) (hδ1 : δ < 1) (hε : 0 < ε) (hε1 : ε < 1)
    (hcond :
      (m : ℝ) * (n : ℝ) / 2 * Real.log ((δ - 1 / 4)⁻¹) +
          (n : ℝ) * ((n : ℝ) + 1) * Real.log μ +
          (n : ℝ) * ((m : ℝ) - (n : ℝ)) / 2 * Real.log ((2 / 3 : ℝ) * ((m : ℝ) - (n : ℝ))) +
          (n : ℝ) * Real.log (3 * Real.sqrt n) + 1 <
        Real.log ((N : ℝ) * ε)) :
    2 ≤ N ∧
      (2 ≤ m - n →
        ((δ - 1 / 4)⁻¹) ^ (((m - 1 : ℕ) : ℝ) / 2) *
            ((2 / 3 : ℝ) * (m - n : ℕ)) ^ (((m - n : ℕ) : ℝ) / 2) * μ ^ n <
          kEps n N ε / (Real.sqrt n * μ)) ∧
      (m - n = 1 →
        ((δ - 1 / 4)⁻¹) ^ (((m - 1 : ℕ) : ℝ) / 2) * μ ^ n <
          kEpsSharp n N ε / (Real.sqrt n * μ)) :=
  step3_algoI_bound_of_log_pi_sq hμ hn hnm hN hδ hδ1 hε hε1
    (by linarith [log_pi_sq_div_six_lt_one])

/-- Base-`2` logarithm parameter implication for the orthogonal lattice algorithm. -/
theorem step3_algoI_bound_of_logb {m n N : ℕ} {μ δ ε : ℝ}
    (hμ : 1 ≤ μ) (hn : 3 ≤ n) (hnm : n < m) (hN : 0 < N)
    (hδ : 1 / 4 < δ) (hδ1 : δ < 1) (hε : 0 < ε) (hε1 : ε < 1)
    (hcond :
      (m : ℝ) * (n : ℝ) / 2 * Real.logb 2 ((δ - 1 / 4)⁻¹) +
          (n : ℝ) * ((n : ℝ) + 1) * Real.logb 2 μ +
          (n : ℝ) * ((m : ℝ) - (n : ℝ)) / 2 * Real.logb 2 ((2 / 3 : ℝ) * ((m : ℝ) - (n : ℝ))) +
          (n : ℝ) * Real.logb 2 (3 * Real.sqrt n) + 1 <
        Real.logb 2 ((N : ℝ) * ε)) :
    2 ≤ N ∧
      (2 ≤ m - n →
        ((δ - 1 / 4)⁻¹) ^ (((m - 1 : ℕ) : ℝ) / 2) *
            ((2 / 3 : ℝ) * (m - n : ℕ)) ^ (((m - n : ℕ) : ℝ) / 2) * μ ^ n <
          kEps n N ε / (Real.sqrt n * μ)) ∧
      (m - n = 1 →
        ((δ - 1 / 4)⁻¹) ^ (((m - 1 : ℕ) : ℝ) / 2) * μ ^ n <
          kEpsSharp n N ε / (Real.sqrt n * μ)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_pi6_lt_log2 : Real.log (Real.pi ^ 2 / 6) < Real.log 2 :=
    Real.log_lt_log (div_pos (sq_pos_of_pos Real.pi_pos) (by norm_num)) pi_sq_div_six_lt_two
  have hmul := mul_lt_mul_of_pos_right hcond hlog2_pos
  simp only [← Real.log_div_log] at hmul
  have hlog2_ne : Real.log 2 ≠ 0 := hlog2_pos.ne'
  have hsimp :
      ((m : ℝ) * (n : ℝ) / 2 * (Real.log ((δ - 1 / 4)⁻¹) / Real.log 2) +
          (n : ℝ) * ((n : ℝ) + 1) * (Real.log μ / Real.log 2) +
          (n : ℝ) * ((m : ℝ) - (n : ℝ)) / 2 *
            (Real.log ((2 / 3 : ℝ) * ((m : ℝ) - (n : ℝ))) / Real.log 2) +
          (n : ℝ) * (Real.log (3 * Real.sqrt n) / Real.log 2) + 1) * Real.log 2 =
        (m : ℝ) * (n : ℝ) / 2 * Real.log ((δ - 1 / 4)⁻¹) +
          (n : ℝ) * ((n : ℝ) + 1) * Real.log μ +
          (n : ℝ) * ((m : ℝ) - (n : ℝ)) / 2 * Real.log ((2 / 3 : ℝ) * ((m : ℝ) - (n : ℝ))) +
          (n : ℝ) * Real.log (3 * Real.sqrt n) + Real.log 2 := by field_simp
  rw [hsimp, div_mul_cancel₀ _ hlog2_ne] at hmul
  exact step3_algoI_bound_of_log_pi_sq hμ hn hnm hN hδ hδ1 hε hε1 (by linarith)

private lemma step3_algoII_bound_of_log_pi_sq {m n N : ℕ} {μ δ ε : ℝ}
    (hμ : 1 ≤ μ) (hn : 3 ≤ n) (hnm : n < m) (hN : 0 < N)
    (hδ : 1 / 4 < δ) (hδ1 : δ < 1) (hε : 0 < ε) (hε1 : ε < 1)
    (hcond :
      (m : ℝ) * (n : ℝ) / 2 * Real.log ((δ - 1 / 4)⁻¹) +
          (n : ℝ) * ((n : ℝ) + 2) * Real.log μ +
          (n : ℝ) * Real.log (3 * (n : ℝ) ^ 2) + Real.log (Real.pi ^ 2 / 6) <
        Real.log ((N : ℝ) * ε)) :
    2 ≤ N ∧
      ((δ - 1 / 4)⁻¹) ^ (((m - 1 : ℕ) : ℝ) / 2) * (n : ℝ) * μ ^ 2 * ellEps n N ε <
        (N : ℝ) / μ ^ n := by
  set c : ℝ := (δ - 1 / 4)⁻¹
  have hc_gt1 : 1 < c := (one_lt_inv₀ (by linarith)).mpr (by linarith)
  have hc_pos : 0 < c := by linarith
  have hlogc_pos : 0 < Real.log c := Real.log_pos hc_gt1
  have hlogμ_nonneg : 0 ≤ Real.log μ := Real.log_nonneg hμ
  have hpi6_pos : 0 < Real.pi ^ 2 / 6 := div_pos (sq_pos_of_pos Real.pi_pos) (by norm_num)
  have hlog_pi6_pos : 0 < Real.log (Real.pi ^ 2 / 6) :=
    Real.log_pos (by nlinarith [Real.pi_gt_three])
  have h3n2_gt1 : 1 < 3 * (n : ℝ) ^ 2 := by
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hlog_3n2_pos : 0 < Real.log (3 * (n : ℝ) ^ 2) := Real.log_pos h3n2_gt1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hN2 : 2 ≤ N := by
    by_contra hN_lt
    have hlog_neg : Real.log ((N : ℝ) * ε) < 0 := by
      rw [show N = 1 by omega, Nat.cast_one, one_mul]; exact Real.log_neg hε hε1
    have ht1 : 0 < (m : ℝ) * (n : ℝ) / 2 * Real.log c := by positivity
    have ht2 : 0 ≤ (n : ℝ) * ((n : ℝ) + 2) * Real.log μ := by positivity
    have ht3 : 0 < (n : ℝ) * Real.log (3 * (n : ℝ) ^ 2) := by positivity
    linarith
  have hm1_nat : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hc_coeff : (n : ℝ) * (((m - 1 : ℕ) : ℝ) / 2) * Real.log c <
      (m : ℝ) * (n : ℝ) / 2 * Real.log c := by
    rw [hm1_nat]; exact mul_lt_mul_of_pos_right (by nlinarith) hlogc_pos
  have hμ_pos : 0 < μ := by linarith
  set B : ℝ := c ^ (((m - 1 : ℕ) : ℝ) / 2) * μ ^ (n + 2) * (3 * (n : ℝ) ^ 2)
  have hB_pos : 0 < B := by positivity
  have hlogB : Real.log (B ^ n * (Real.pi ^ 2 / 6)) =
      (n : ℝ) * (((m - 1 : ℕ) : ℝ) / 2) * Real.log c +
        (n : ℝ) * ((n : ℝ) + 2) * Real.log μ +
        (n : ℝ) * Real.log (3 * (n : ℝ) ^ 2) + Real.log (Real.pi ^ 2 / 6) := by
    rw [Real.log_mul (pow_pos hB_pos n).ne' hpi6_pos.ne', Real.log_pow]
    dsimp [B]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (Real.rpow_pos_of_pos hc_pos _).ne' (pow_pos hμ_pos (n + 2)).ne',
      Real.log_rpow hc_pos, Real.log_pow]
    push_cast; ring
  have hexp_lt : B ^ n * (Real.pi ^ 2 / 6) < (N : ℝ) * ε :=
    (Real.log_lt_log_iff (by positivity) (by positivity)).mp (by rw [hlogB]; linarith)
  have hdiv_eps : B ^ n * (Real.pi ^ 2 / (6 * ε)) < (N : ℝ) :=
    (show B ^ n * (Real.pi ^ 2 / (6 * ε)) = B ^ n * (Real.pi ^ 2 / 6) / ε by field_simp).trans_lt
      ((div_lt_iff₀ hε).mpr hexp_lt)
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hfN : ((N : ℝ) ^ (1 - (1 : ℝ) / n)) ^ n = (N : ℝ) ^ (n - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN_real.le]
    have hexpN : (1 - (1 : ℝ) / n) * (n : ℝ) = ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; field_simp
    rw [hexpN, Real.rpow_natCast]
  have hpow_lhs :
      (c ^ (((m - 1 : ℕ) : ℝ) / 2) * (n : ℝ) * μ ^ 2 * ellEps n N ε * μ ^ n) ^ n =
        B ^ n * (Real.pi ^ 2 / (6 * ε)) * (N : ℝ) ^ (n - 1) := by
    rw [ellEps_def, show c ^ (((m - 1 : ℕ) : ℝ) / 2) * (n : ℝ) * μ ^ 2 *
        (3 * (n : ℝ) * (Real.pi ^ 2 / (6 * ε)) ^ ((1 : ℝ) / n) *
          (N : ℝ) ^ (1 - (1 : ℝ) / n)) * μ ^ n =
        B * (Real.pi ^ 2 / (6 * ε)) ^ ((1 : ℝ) / n) * (N : ℝ) ^ (1 - (1 : ℝ) / n) by
          dsimp [B]; rw [pow_add]; ring,
      mul_pow, mul_pow, rpow_one_div_pow (by positivity) (by omega), hfN]
  have hpow_lt :
      (c ^ (((m - 1 : ℕ) : ℝ) / 2) * (n : ℝ) * μ ^ 2 * ellEps n N ε * μ ^ n) ^ n <
        (N : ℝ) ^ n := by
    rw [hpow_lhs]
    refine (mul_lt_mul_of_pos_right hdiv_eps (pow_pos hN_real (n - 1))).trans_eq ?_
    conv_rhs => rw [← Nat.add_sub_of_le (show 1 ≤ n by omega), pow_add, pow_one]
  exact ⟨hN2, (lt_div_iff₀ (pow_pos hμ_pos n)).mpr
    (lt_of_pow_lt_pow_left₀ n hN_real.le hpow_lt)⟩

/-- Natural-logarithm parameter implication for the congruence lattice algorithm: `2 ≤ N` and
`c^((m-1)/2) * n * μ^2 * ellEps n N ε < N / μ^n`. -/
theorem step3_algoII_bound_of_log {m n N : ℕ} {μ δ ε : ℝ}
    (hμ : 1 ≤ μ) (hn : 3 ≤ n) (hnm : n < m) (hN : 0 < N)
    (hδ : 1 / 4 < δ) (hδ1 : δ < 1) (hε : 0 < ε) (hε1 : ε < 1)
    (hcond :
      (m : ℝ) * (n : ℝ) / 2 * Real.log ((δ - 1 / 4)⁻¹) +
          (n : ℝ) * ((n : ℝ) + 2) * Real.log μ +
          (n : ℝ) * Real.log (3 * (n : ℝ) ^ 2) + 1 <
        Real.log ((N : ℝ) * ε)) :
    2 ≤ N ∧
      ((δ - 1 / 4)⁻¹) ^ (((m - 1 : ℕ) : ℝ) / 2) * (n : ℝ) * μ ^ 2 * ellEps n N ε <
        (N : ℝ) / μ ^ n :=
  step3_algoII_bound_of_log_pi_sq hμ hn hnm hN hδ hδ1 hε hε1
    (by linarith [log_pi_sq_div_six_lt_one])

/-- Base-`2` logarithm parameter implication for the congruence lattice algorithm. -/
theorem step3_algoII_bound_of_logb {m n N : ℕ} {μ δ ε : ℝ}
    (hμ : 1 ≤ μ) (hn : 3 ≤ n) (hnm : n < m) (hN : 0 < N)
    (hδ : 1 / 4 < δ) (hδ1 : δ < 1) (hε : 0 < ε) (hε1 : ε < 1)
    (hcond :
      (m : ℝ) * (n : ℝ) / 2 * Real.logb 2 ((δ - 1 / 4)⁻¹) +
          (n : ℝ) * ((n : ℝ) + 2) * Real.logb 2 μ +
          (n : ℝ) * Real.logb 2 (3 * (n : ℝ) ^ 2) + 1 <
        Real.logb 2 ((N : ℝ) * ε)) :
    2 ≤ N ∧
      ((δ - 1 / 4)⁻¹) ^ (((m - 1 : ℕ) : ℝ) / 2) * (n : ℝ) * μ ^ 2 * ellEps n N ε <
        (N : ℝ) / μ ^ n := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_pi6_lt_log2 : Real.log (Real.pi ^ 2 / 6) < Real.log 2 :=
    Real.log_lt_log (div_pos (sq_pos_of_pos Real.pi_pos) (by norm_num)) pi_sq_div_six_lt_two
  have hmul := mul_lt_mul_of_pos_right hcond hlog2_pos
  simp only [← Real.log_div_log] at hmul
  have hlog2_ne : Real.log 2 ≠ 0 := hlog2_pos.ne'
  have hsimp :
      ((m : ℝ) * (n : ℝ) / 2 * (Real.log ((δ - 1 / 4)⁻¹) / Real.log 2) +
          (n : ℝ) * ((n : ℝ) + 2) * (Real.log μ / Real.log 2) +
          (n : ℝ) * (Real.log (3 * (n : ℝ) ^ 2) / Real.log 2) + 1) * Real.log 2 =
        (m : ℝ) * (n : ℝ) / 2 * Real.log ((δ - 1 / 4)⁻¹) +
          (n : ℝ) * ((n : ℝ) + 2) * Real.log μ +
          (n : ℝ) * Real.log (3 * (n : ℝ) ^ 2) + Real.log 2 := by field_simp
  rw [hsimp, div_mul_cancel₀ _ hlog2_ne] at hmul
  exact step3_algoII_bound_of_log_pi_sq hμ hn hnm hN hδ hδ1 hε hε1 (by linarith)

end Papers.arxiv_2111_05436
