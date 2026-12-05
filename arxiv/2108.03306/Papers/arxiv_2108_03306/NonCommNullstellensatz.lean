module

/- Source paper attribution (adapted work):
Zhengheng Bao and Zinovy Reichstein, "A non-commutative Nullstellensatz",
arXiv:2108.03306, https://arxiv.org/abs/2108.03306 (published in Journal of Algebra and
Its Applications, 2022, DOI: 10.1142/s0219498823500925).
Copyright (c) 2021 Zhengheng Bao, Zinovy Reichstein.
Licensed under CC BY 4.0: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Provided without warranties (CC BY 4.0, Section 5).
Adapted into an AI-generated Lean 4 formalization; no endorsement by the authors is implied. -/

public import PaperLib.RingTheory.Nullstellensatz.Laksov
public import Papers.arxiv_2108_03306.Polarization
public import Papers.arxiv_2108_03306.PolynomialFunctions

import Mathlib.Analysis.Quaternion
import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Kernel
import TauCeti.Algebra.Central.Quaternion

/-!
# The Non-Commutative Nullstellensatz and $D$-Radical Ideals

This module formalizes the definitions of $\mathrm{Rad}_D(J)$ and $\mathrm{Rad}'_D(J)$, both parts
of Theorem 1, and Proposition 4 on $D$-radical ideals from Bao–Reichstein's
*A non-commutative Nullstellensatz* (`arXiv:2108.03306`).

For a finite-dimensional central simple algebra $D$ of degree $s$ over a field $K$ and a two-sided
ideal $J$ of $P_{D,n}$, the non-commutative $K$-radicals `radDSet J` and `radD'Set J` ask for a
homogeneous quasi-anisotropic form $p \in K[z_1, \dots, z_m]$ and parameters either in the center
$C_{D,n}$ (`radDSet`) or of the form $N_D(g_i)$ for $g_i \in P_{D,n}$ (`radD'Set`) such that
$p(\dots, N_D(f)) \in J$. When $K$ is infinite and $D$ is a central division algebra,
`thm_main_a` identifies the vanishing ideal $\mathcal{I}(\mathcal{Z}(J))$ with `radD J`, proving in
particular that `radD J` is a two-sided ideal. When $\mathrm{char}(K) \nmid s!$, the polarization
spanning theorem (`Polarization.lean`) shows `radDSet J = radD'Set J` (`radDSet_eq_radD'Set`,
`thm_main_b`) for any finite-dimensional central simple $K$-algebra $D$. Finally, Section 4
(`IsDRadical`, `IsKRadicalCenter`, `isDRadical_iff_isKRadicalCenter`) characterizes $D$-radical
two-sided ideals of $P_{D,n}$ as those whose central contraction $J_c = J \cap C_{D,n}$ is
$K$-radical.

## Main declarations

* `Papers.arxiv_2108_03306.radDSet`, `Papers.arxiv_2108_03306.radD'Set`: basis-free
  non-commutative $K$-radical sets $\mathrm{Rad}_D(J)$ and $\mathrm{Rad}'_D(J)$.
* `Papers.arxiv_2108_03306.mem_radDSet_iff_mem_kRadical_coordContraction`: equivalence between
  $f \in \mathrm{Rad}_D(J)$ and $N_D(f) \in \mathrm{Rad}_K(J_c)$ under a coordinate basis.
* `Papers.arxiv_2108_03306.vanishingIdealD_zeroLocusD_eq_radDSet`,
  `Papers.arxiv_2108_03306.radD`, `Papers.arxiv_2108_03306.thm_main_a`: Theorem 1(a),
  $\mathcal{I}(\mathcal{Z}(J)) = \mathrm{Rad}_D(J)$ as two-sided ideals.
* `Papers.arxiv_2108_03306.radDSet_eq_radD'Set`, `Papers.arxiv_2108_03306.radD'`,
  `Papers.arxiv_2108_03306.thm_main_b`, `Papers.arxiv_2108_03306.thm_main`: Theorem 1(b),
  $\mathrm{Rad}_D(J) = \mathrm{Rad}'_D(J)$ when $\mathrm{char}(K) \nmid s!$.
* `Papers.arxiv_2108_03306.IsDRadical`, `Papers.arxiv_2108_03306.IsKRadicalCenter`,
  `Papers.arxiv_2108_03306.isDRadical_iff_isKRadicalCenter`,
  `Papers.arxiv_2108_03306.isDRadical_iff_isKRadical_coordContraction`: $D$-radical ideals and
  Proposition 4.
* `Papers.arxiv_2108_03306.section2_proof_jc_counterexample`: counterexample showing that the
  parameters $f_1, \dots, f_{m-1}$ in the definition of $\mathrm{Rad}_D(J)$ must range over
  $C_{D,n}$ rather than $J_c$.

## Source correspondence

- `main.tex` (`arXiv:2108.03306`):
  - Section 1, definitions of $\mathrm{Rad}_D(J)$ and $\mathrm{Rad}'_D(J)$:
    `radDSet`, `mem_radDSet_iff_mem_kRadical_coordContraction`, `radD'Set`.
  - Section 1–3, Theorem 1: `thm_main_a`, `thm_main_b`, `thm_main`.
  - Section 4, Proposition 4: `IsDRadical`,
    `isDRadical_iff_radD_eq_self`, `IsKRadicalCenter`, `isDRadical_iff_isKRadicalCenter`,
    `isDRadical_iff_isKRadical_coordContraction`.

## Formalization notes

* Section 2 (line 259 of `main.tex`): the proof of Theorem 1(a)
  writes $f_1, \dots, f_{m-1} \in J_c$ where the definition of $\mathrm{Rad}_D(J)$ takes
  $f_1, \dots, f_{m-1} \in C_{D,n}$. Over $K = \mathbb{R}$, $D = \mathbb{H}$, $n = 1$, and
  $J = (y_{1,0}^2 + 1)$, we have $1 \in \mathrm{Rad}_{\mathbb{H}}(J)$, whereas requiring
  $f_i \in J_c$ makes $p(f_1, \dots, f_{m-1}, N_{\mathbb{H}}(1)) \in J_c$ impossible
  (`Papers.arxiv_2108_03306.section2_proof_jc_counterexample`). The proof of `thm_main_a` uses
  $f_i \in C_{D,n}$ directly.
-/

@[expose] public section

open scoped TensorProduct _root_.Quaternion

namespace Papers.arxiv_2108_03306

private lemma aeval_snoc_center_eval {K D : Type*} [Field K] [Ring D] [Algebra K D]
    {n m : ℕ} (p : MvPolynomial (Fin (m + 1)) K)
    (g : Fin m → Subalgebra.center K (PolyFun K D n)) (h : Subalgebra.center K (PolyFun K D n))
    (a : Fin n → D) (r : Fin m → K) (s : K)
    (hr : ∀ i : Fin m, algebraMap K D (r i) = ((g i : PolyFun K D n) : (Fin n → D) → D) a)
    (hs : algebraMap K D s = ((h : PolyFun K D n) : (Fin n → D) → D) a) :
    (((MvPolynomial.aeval (Fin.snoc g h) p : Subalgebra.center K (PolyFun K D n)) :
        PolyFun K D n) : (Fin n → D) → D) a =
      algebraMap K D (MvPolynomial.eval (Fin.snoc r s) p) := by
  let ev : Subalgebra.center K (PolyFun K D n) →ₐ[K] D :=
    (PolyFun.evalAlgHom a).comp (Subalgebra.center K (PolyFun K D n)).val
  have heq :
      ev.toRingHom.comp (MvPolynomial.aeval (Fin.snoc g h)).toRingHom =
        (algebraMap K D).comp (MvPolynomial.eval (Fin.snoc r s)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro k
      refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · simpa [ev] using hs.symm
      · simpa [ev] using (hr i).symm
  exact RingHom.congr_fun heq p

/-! ### The radical sets `Rad_D(J)` and `Rad'_D(J)` -/

section RadicalSets

variable {K D : Type*} [Field K] [Ring D] [Algebra K D]
  [Algebra.IsCentral K D] [IsSimpleRing D] [FiniteDimensional K D] {n : ℕ}

/-- The non-commutative $K$-radical set $\mathrm{Rad}_D(J)$ of a two-sided ideal $J$ of
`PolyFun K D n`: the set of polynomial functions $f$ for which there exist $m : \mathbb{N}$, a
homogeneous quasi-anisotropic polynomial $p \in K[z_0, \dots, z_m]$, and $g_0, \dots, g_{m-1}$ in
the center $C_{D,n}$ with $p(g_0, \dots, g_{m-1}, N_D(f)) \in J$. -/
def radDSet (J : TwoSidedIdeal (PolyFun K D n)) : Set (PolyFun K D n) :=
  {f | ∃ (m : ℕ) (p : MvPolynomial (Fin (m + 1)) K) (d : ℕ)
      (g : Fin m → Subalgebra.center K (PolyFun K D n)),
    p.IsHomogeneous d ∧ p.IsQuasiAnisotropic ∧
    ((MvPolynomial.aeval (Fin.snoc g (normFun f)) p :
      Subalgebra.center K (PolyFun K D n)) : PolyFun K D n) ∈ J}

/-- Definitional formula for `radDSet`. -/
theorem radDSet_def (J : TwoSidedIdeal (PolyFun K D n)) :
    radDSet J =
      {f | ∃ (m : ℕ) (p : MvPolynomial (Fin (m + 1)) K) (d : ℕ)
          (g : Fin m → Subalgebra.center K (PolyFun K D n)),
        p.IsHomogeneous d ∧ p.IsQuasiAnisotropic ∧
        ((MvPolynomial.aeval (Fin.snoc g (normFun f)) p :
          Subalgebra.center K (PolyFun K D n)) : PolyFun K D n) ∈ J} :=
  rfl

/-- Membership characterization for `radDSet`. -/
@[simp, grind =]
theorem mem_radDSet_iff {J : TwoSidedIdeal (PolyFun K D n)} {f : PolyFun K D n} :
    f ∈ radDSet J ↔
      ∃ (m : ℕ) (p : MvPolynomial (Fin (m + 1)) K) (d : ℕ)
          (g : Fin m → Subalgebra.center K (PolyFun K D n)),
        p.IsHomogeneous d ∧ p.IsQuasiAnisotropic ∧
        ((MvPolynomial.aeval (Fin.snoc g (normFun f)) p :
          Subalgebra.center K (PolyFun K D n)) : PolyFun K D n) ∈ J :=
  Iff.rfl

/-- Membership in `radDSet J` is unchanged by requiring the witnessing form `p` to have positive
degree `0 < d`. -/
theorem mem_radDSet_iff_pos_deg {J : TwoSidedIdeal (PolyFun K D n)} {f : PolyFun K D n} :
    f ∈ radDSet J ↔
      ∃ (m : ℕ) (p : MvPolynomial (Fin (m + 1)) K) (d : ℕ)
          (g : Fin m → Subalgebra.center K (PolyFun K D n)),
        0 < d ∧ p.IsHomogeneous d ∧ p.IsQuasiAnisotropic ∧
        ((MvPolynomial.aeval (Fin.snoc g (normFun f)) p :
          Subalgebra.center K (PolyFun K D n)) : PolyFun K D n) ∈ J := by
  refine ⟨?_, fun ⟨m, p, d, g, _, hhom, hqa, hmem⟩ ↦ ⟨m, p, d, g, hhom, hqa, hmem⟩⟩
  rintro ⟨m, p, d, g, hhom, hqa, hmem⟩
  refine ⟨m, MvPolynomial.X (Fin.last m) * p, d + 1, g, Nat.succ_pos d, ?_, ?_, ?_⟩
  · exact Nat.add_comm 1 d ▸ (MvPolynomial.isHomogeneous_X K (Fin.last m)).mul hhom
  · simpa only [pow_one] using hqa.X_last_pow_mul 1
  · rw [map_mul, MvPolynomial.aeval_X, Fin.snoc_last]
    exact J.mul_mem_left _ _ hmem

/-- Over an infinite field `K`, for any finite `K`-basis `b` of `D`, `f ∈ radDSet J` if and only
if the coordinate polynomial of `normFun f` belongs to
`MvPolynomial.kRadical (coordContraction b J)`. -/
theorem mem_radDSet_iff_mem_kRadical_coordContraction {ι : Type*} [Fintype ι] [Infinite K]
    (b : Module.Basis ι K D) {J : TwoSidedIdeal (PolyFun K D n)} {f : PolyFun K D n} :
    f ∈ radDSet J ↔
      (centerPolyFunAlgEquiv b).symm (normFun f) ∈
        MvPolynomial.kRadical (coordContraction b J) := by
  rw [mem_radDSet_iff, MvPolynomial.mem_kRadical_iff]
  constructor
  · rintro ⟨m, p, d, g, hhom, hqa, hmem⟩
    refine ⟨m, p, d, fun i ↦ (centerPolyFunAlgEquiv b).symm (g i), hhom, hqa, ?_⟩
    rw [mem_coordContraction_iff]
    have heq :
        MvPolynomial.aeval (Fin.snoc (fun i ↦ (centerPolyFunAlgEquiv b).symm (g i))
            ((centerPolyFunAlgEquiv b).symm (normFun f))) p =
          (centerPolyFunAlgEquiv b).symm
            (MvPolynomial.aeval (Fin.snoc g (normFun f)) p) := by
      change _ = (((centerPolyFunAlgEquiv b).symm.toAlgHom.comp
        (MvPolynomial.aeval (Fin.snoc g (normFun f)))) p)
      rw [MvPolynomial.comp_aeval]
      congr 1
      ext k
      refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp
    rw [heq]
    change (((centerPolyFunAlgEquiv b ((centerPolyFunAlgEquiv b).symm
      (MvPolynomial.aeval (Fin.snoc g (normFun f)) p)) :
        Subalgebra.center K (PolyFun K D n)) : PolyFun K D n)) ∈ J
    rw [AlgEquiv.apply_symm_apply]
    exact hmem
  · rintro ⟨m, p, d, g, hhom, hqa, hmem⟩
    refine ⟨m, p, d, fun i ↦ centerPolyFunAlgEquiv b (g i), hhom, hqa, ?_⟩
    have heq :
        MvPolynomial.aeval (Fin.snoc (fun i ↦ centerPolyFunAlgEquiv b (g i)) (normFun f)) p =
          centerPolyFunAlgEquiv b
            (MvPolynomial.aeval (Fin.snoc g ((centerPolyFunAlgEquiv b).symm (normFun f))) p) := by
      change _ = (((centerPolyFunAlgEquiv b).toAlgHom.comp
        (MvPolynomial.aeval (Fin.snoc g ((centerPolyFunAlgEquiv b).symm (normFun f))))) p)
      rw [MvPolynomial.comp_aeval]
      congr 1
      ext k
      refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp
    rw [heq]
    exact (mem_coordContraction_iff b).mp hmem

private theorem coord_function_mem_twoSidedIdeal {ι : Type*}
    (b : Module.Basis ι K D) {J : TwoSidedIdeal (PolyFun K D n)} {f : PolyFun K D n}
    (hf : f ∈ J) (k : ι) :
    ∃ g : Subalgebra.center K (PolyFun K D n),
      (g : PolyFun K D n) ∈ J ∧
        ∀ x : Fin n → D, ((g : PolyFun K D n) : (Fin n → D) → D) x =
          algebraMap K D (b.repr (f.1 x) k) := by
  have _ : IsAzumaya K D := IsSimpleRing.isAzumaya K D
  let T : Module.End K D := (Algebra.linearMap K D).comp (b.coord k)
  obtain ⟨u, hu⟩ := (IsAzumaya.bij (R := K) (A := D)).surjective T
  have hmem : ∀ w : D ⊗[K] Dᵐᵒᵖ,
      ∃ g : PolyFun K D n, g ∈ J ∧ ∀ x, g.1 x = AlgHom.mulLeftRight K D w (f.1 x) := fun w ↦ by
    induction w using TensorProduct.inductionOn with
    | tmul a c =>
      refine ⟨PolyFun.const a * f * PolyFun.const c.unop,
        J.mul_mem_right _ _ (J.mul_mem_left _ _ hf), fun x ↦ ?_⟩
      simp [AlgHom.mulLeftRight_apply]
    | add w₁ w₂ hw₁ hw₂ =>
      obtain ⟨g₁, hg₁, h1⟩ := hw₁
      obtain ⟨g₂, hg₂, h2⟩ := hw₂
      exact ⟨g₁ + g₂, J.add_mem hg₁ hg₂, fun x ↦ by simp [h1 x, h2 x]⟩
  obtain ⟨g, hgJ, hgval⟩ := hmem u
  have hcent : g ∈ Subalgebra.center K (PolyFun K D n) := by
    rw [mem_center_polyFun_iff]
    intro x
    refine ⟨b.repr (f.1 x) k, ?_⟩
    rw [hgval x, hu]
    rfl
  refine ⟨⟨g, hcent⟩, hgJ, fun x ↦ ?_⟩
  rw [hgval x, hu]
  rfl

/-- For any two-sided ideal `J` of `PolyFun K D n`, if `f ∈ J` then `normFun f ∈ J`. -/
theorem normFun_mem_of_mem {J : TwoSidedIdeal (PolyFun K D n)} {f : PolyFun K D n}
    (hf : f ∈ J) : ((normFun f : Subalgebra.center K (PolyFun K D n)) : PolyFun K D n) ∈ J := by
  let b := Module.finBasis K D
  have hcoord : ∀ k, ∃ g : Subalgebra.center K (PolyFun K D n),
      (g : PolyFun K D n) ∈ J ∧
        ∀ x : Fin n → D, ((g : PolyFun K D n) : (Fin n → D) → D) x =
          algebraMap K D (b.repr (f.1 x) k) :=
    fun k ↦ coord_function_mem_twoSidedIdeal b hf k
  choose g hgJ hgval using hcoord
  have heq : normFun f = MvPolynomial.aeval g (Algebra.reducedNormPoly K b) := by
    apply Subtype.ext
    apply Subtype.ext
    ext x
    rw [normFun_apply]
    let ev : Subalgebra.center K (PolyFun K D n) →ₐ[K] D :=
      (PolyFun.evalAlgHom x).comp (Subalgebra.center K (PolyFun K D n)).val
    have hring :
        ev.toRingHom.comp (MvPolynomial.aeval g).toRingHom =
          (algebraMap K D).comp (MvPolynomial.eval (b.repr (f.1 x))) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp
      · intro k
        simpa [ev] using hgval k x
    change algebraMap K D (TauCeti.Algebra.reducedNorm K D (f.1 x)) =
      ev (MvPolynomial.aeval g (Algebra.reducedNormPoly K b))
    rw [← Algebra.eval_reducedNormPoly K b (f.1 x)]
    exact (RingHom.congr_fun hring (Algebra.reducedNormPoly K b)).symm
  rw [heq]
  have hmem := Algebra.aeval_reducedNormPoly_mem_ideal (K := K) b (centralContraction J)
    (c := g) (fun k ↦ hgJ k)
  exact (mem_centralContraction_iff).mp hmem

/-- Every two-sided ideal `J` is contained in `radDSet J`. -/
theorem subset_radDSet (J : TwoSidedIdeal (PolyFun K D n)) :
    (J : Set (PolyFun K D n)) ⊆ radDSet J := by
  intro f hf
  refine ⟨0, MvPolynomial.X (Fin.last 0), 1, Fin.elim0,
    MvPolynomial.isHomogeneous_X K (Fin.last 0),
    by simpa only [pow_one] using
      MvPolynomial.isQuasiAnisotropic_X_last_pow (R := K) (m := 0) (r := 1) le_rfl,
    ?_⟩
  simpa only [MvPolynomial.aeval_X, Fin.snoc_last] using normFun_mem_of_mem (SetLike.mem_coe.mp hf)

/-- `radDSet` is monotone with respect to ideal inclusion. -/
theorem radDSet_mono {J₁ J₂ : TwoSidedIdeal (PolyFun K D n)} (hJ : J₁ ≤ J₂) :
    radDSet J₁ ⊆ radDSet J₂ :=
  fun _ ⟨m, p, d, g, hhom, hqa, hmem⟩ ↦ ⟨m, p, d, g, hhom, hqa, hJ hmem⟩

/-- The non-commutative $K$-radical set $\mathrm{Rad}'_D(J)$ of a two-sided ideal $J$ of
`PolyFun K D n`: the set of polynomial functions $f$ for which there exist $m : \mathbb{N}$, a
homogeneous quasi-anisotropic polynomial $p \in K[z_0, \dots, z_m]$, and $g_0, \dots, g_{m-1} \in
P_{D,n}$ with $p(N_D(g_0), \dots, N_D(g_{m-1}), N_D(f)) \in J$. -/
def radD'Set (J : TwoSidedIdeal (PolyFun K D n)) : Set (PolyFun K D n) :=
  {f | ∃ (m : ℕ) (p : MvPolynomial (Fin (m + 1)) K) (d : ℕ) (g : Fin m → PolyFun K D n),
    p.IsHomogeneous d ∧ p.IsQuasiAnisotropic ∧
    ((MvPolynomial.aeval (Fin.snoc (fun i ↦ normFun (g i)) (normFun f)) p :
      Subalgebra.center K (PolyFun K D n)) : PolyFun K D n) ∈ J}

/-- Definitional formula for `radD'Set`. -/
theorem radD'Set_def (J : TwoSidedIdeal (PolyFun K D n)) :
    radD'Set J =
      {f | ∃ (m : ℕ) (p : MvPolynomial (Fin (m + 1)) K) (d : ℕ) (g : Fin m → PolyFun K D n),
        p.IsHomogeneous d ∧ p.IsQuasiAnisotropic ∧
        ((MvPolynomial.aeval (Fin.snoc (fun i ↦ normFun (g i)) (normFun f)) p :
          Subalgebra.center K (PolyFun K D n)) : PolyFun K D n) ∈ J} :=
  rfl

/-- Membership characterization for `radD'Set`. -/
@[simp, grind =]
theorem mem_radD'Set_iff {J : TwoSidedIdeal (PolyFun K D n)} {f : PolyFun K D n} :
    f ∈ radD'Set J ↔
      ∃ (m : ℕ) (p : MvPolynomial (Fin (m + 1)) K) (d : ℕ) (g : Fin m → PolyFun K D n),
        p.IsHomogeneous d ∧ p.IsQuasiAnisotropic ∧
        ((MvPolynomial.aeval (Fin.snoc (fun i ↦ normFun (g i)) (normFun f)) p :
          Subalgebra.center K (PolyFun K D n)) : PolyFun K D n) ∈ J :=
  Iff.rfl

/-- Always `radD'Set J ⊆ radDSet J`. -/
theorem radD'Set_subset_radDSet (J : TwoSidedIdeal (PolyFun K D n)) :
    radD'Set J ⊆ radDSet J :=
  fun _ ⟨m, p, d, g, hhom, hqa, hmem⟩ ↦ ⟨m, p, d, fun i ↦ normFun (g i), hhom, hqa, hmem⟩

/-- Every two-sided ideal `J` is contained in `radD'Set J`. -/
theorem subset_radD'Set (J : TwoSidedIdeal (PolyFun K D n)) :
    (J : Set (PolyFun K D n)) ⊆ radD'Set J := by
  intro f hf
  refine ⟨0, MvPolynomial.X (Fin.last 0), 1, Fin.elim0,
    MvPolynomial.isHomogeneous_X K (Fin.last 0),
    by simpa only [pow_one] using
      MvPolynomial.isQuasiAnisotropic_X_last_pow (R := K) (m := 0) (r := 1) le_rfl,
    ?_⟩
  simpa only [MvPolynomial.aeval_X, Fin.snoc_last] using normFun_mem_of_mem (SetLike.mem_coe.mp hf)

/-- `radD'Set` is monotone with respect to ideal inclusion. -/
theorem radD'Set_mono {J₁ J₂ : TwoSidedIdeal (PolyFun K D n)} (hJ : J₁ ≤ J₂) :
    radD'Set J₁ ⊆ radD'Set J₂ :=
  fun _ ⟨m, p, d, g, hhom, hqa, hmem⟩ ↦ ⟨m, p, d, g, hhom, hqa, hJ hmem⟩

end RadicalSets

/-! ### Theorem 1(a): `I(Z(J)) = Rad_D(J)` -/

section TheoremOneA

variable {K D : Type*} [Field K] [DivisionRing D] [Algebra K D]
  [Algebra.IsCentral K D] [FiniteDimensional K D] {n : ℕ}

/-- Over any central division algebra `D`, `radDSet J ⊆ vanishingIdealD (zeroLocusD J)`. -/
theorem radDSet_subset_vanishingIdealD_zeroLocusD (J : TwoSidedIdeal (PolyFun K D n)) :
    radDSet J ⊆ (vanishingIdealD (K := K) (zeroLocusD J) : Set (PolyFun K D n)) := by
  rintro f ⟨m, p, _, g, _, hqa, hmem⟩
  rw [SetLike.mem_coe, mem_vanishingIdealD_iff]
  intro a ha
  have hvan :
      (((MvPolynomial.aeval (Fin.snoc g (normFun f)) p :
          Subalgebra.center K (PolyFun K D n)) : PolyFun K D n) : (Fin n → D) → D) a = 0 :=
    ha _ hmem
  have hcent : ∀ i : Fin m, ∃ r : K,
      algebraMap K D r = ((g i : PolyFun K D n) : (Fin n → D) → D) a :=
    fun i ↦ mem_center_polyFun_iff.mp (g i).2 a
  choose r hr using hcent
  have hev := aeval_snoc_center_eval p g (normFun f) a r (TauCeti.Algebra.reducedNorm K D (f.1 a))
    hr (normFun_apply f a).symm
  rw [hvan] at hev
  have hp0 : MvPolynomial.eval (Fin.snoc r (TauCeti.Algebra.reducedNorm K D (f.1 a))) p = 0 :=
    RingHom.injective (algebraMap K D) (by simpa using hev.symm)
  have hlast : TauCeti.Algebra.reducedNorm K D (f.1 a) = 0 := by
    simpa using hqa _ hp0
  have hnorm0 : ((normFun f : PolyFun K D n) : (Fin n → D) → D) a = 0 := by
    rw [normFun_apply, hlast, map_zero]
  exact (normFun_eq_zero_at_iff f a).mp hnorm0

/-- **Non-commutative Nullstellensatz (set form).** Let `K` be an infinite field, `D` a
finite-dimensional central division algebra over `K`, and `J` a two-sided ideal in
`PolyFun K D n`. Then `vanishingIdealD (zeroLocusD J) = radDSet J` as sets. -/
theorem vanishingIdealD_zeroLocusD_eq_radDSet [Infinite K]
    (J : TwoSidedIdeal (PolyFun K D n)) :
    (vanishingIdealD (K := K) (zeroLocusD J) : Set (PolyFun K D n)) = radDSet J := by
  refine Set.Subset.antisymm ?_ (radDSet_subset_vanishingIdealD_zeroLocusD J)
  intro f hf
  let b := Module.finBasis K D
  rw [mem_radDSet_iff_mem_kRadical_coordContraction b, centerPolyFunAlgEquiv_symm_normFun b f]
  refine Algebra.aeval_reducedNormPoly_mem_ideal (K := K) b
    (MvPolynomial.kRadical (coordContraction b J)) fun k ↦ ?_
  rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_kRadical, MvPolynomial.mem_vanishingIdeal_iff]
  intro y hy
  have hx : (coordEquiv b).symm y ∈ zeroLocusD J := by
    rw [zeroLocusD_eq_preimage_zeroLocus_coordContraction b J, Set.mem_preimage,
      Equiv.apply_symm_apply]
    exact hy
  have hfx0 : f.1 ((coordEquiv b).symm y) = 0 := (mem_vanishingIdealD_iff.mp hf) _ hx
  have hev : MvPolynomial.eval y (coordPoly b f k) = 0 := by
    have h0 := eval_coordPoly b f k ((coordEquiv b).symm y)
    rw [Equiv.apply_symm_apply, hfx0, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h0
    exact h0
  simpa [MvPolynomial.aeval_def, MvPolynomial.eval_eq'] using hev

/-- The bundled non-commutative $K$-radical two-sided ideal `radD J` of a two-sided ideal
`J : TwoSidedIdeal (PolyFun K D n)`, for an infinite field `K` and finite-dimensional central
division `K`-algebra `D`. -/
noncomputable def radD [Infinite K] (J : TwoSidedIdeal (PolyFun K D n)) :
    TwoSidedIdeal (PolyFun K D n) :=
  TwoSidedIdeal.mk' (radDSet J)
    (by
      rw [← vanishingIdealD_zeroLocusD_eq_radDSet]
      exact (vanishingIdealD (zeroLocusD J)).zero_mem)
    (fun {f g} hf hg ↦ by
      rw [← vanishingIdealD_zeroLocusD_eq_radDSet] at hf hg ⊢
      exact (vanishingIdealD (zeroLocusD J)).add_mem hf hg)
    (fun {f} hf ↦ by
      rw [← vanishingIdealD_zeroLocusD_eq_radDSet] at hf ⊢
      exact (vanishingIdealD (zeroLocusD J)).neg_mem hf)
    (fun {f g} hg ↦ by
      rw [← vanishingIdealD_zeroLocusD_eq_radDSet] at hg ⊢
      exact (vanishingIdealD (zeroLocusD J)).mul_mem_left f g hg)
    (fun {f g} hf ↦ by
      rw [← vanishingIdealD_zeroLocusD_eq_radDSet] at hf ⊢
      exact (vanishingIdealD (zeroLocusD J)).mul_mem_right f g hf)

/-- Carrier formula for `radD`. -/
theorem coe_radD [Infinite K] (J : TwoSidedIdeal (PolyFun K D n)) :
    (radD J : Set (PolyFun K D n)) = radDSet J :=
  TwoSidedIdeal.coe_mk' _ _ _ _ _ _

/-- Membership characterization for `radD`. -/
@[simp, grind =]
theorem mem_radD_iff [Infinite K] {J : TwoSidedIdeal (PolyFun K D n)} {f : PolyFun K D n} :
    f ∈ radD J ↔
      ∃ (m : ℕ) (p : MvPolynomial (Fin (m + 1)) K) (d : ℕ)
          (g : Fin m → Subalgebra.center K (PolyFun K D n)),
        p.IsHomogeneous d ∧ p.IsQuasiAnisotropic ∧
        ((MvPolynomial.aeval (Fin.snoc g (normFun f)) p :
          Subalgebra.center K (PolyFun K D n)) : PolyFun K D n) ∈ J :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ f

/-- **Non-commutative Nullstellensatz (two-sided ideal form).** Let `K` be an infinite field, `D`
be a finite-dimensional central division algebra over `K`, and `J` be a two-sided ideal in
`PolyFun K D n`. Then `vanishingIdealD (zeroLocusD J) = radD J`. -/
theorem thm_main_a [Infinite K] (J : TwoSidedIdeal (PolyFun K D n)) :
    vanishingIdealD (zeroLocusD J) = radD J :=
  SetLike.coe_injective <| (vanishingIdealD_zeroLocusD_eq_radDSet J).trans (coe_radD J).symm

/-- Every two-sided ideal `J` is contained in `radD J`. -/
theorem le_radD [Infinite K] (J : TwoSidedIdeal (PolyFun K D n)) : J ≤ radD J := by
  intro f hf
  rw [← SetLike.mem_coe, coe_radD]
  exact subset_radDSet J (SetLike.mem_coe.mpr hf)

/-- Monotonicity of `radD`. -/
theorem radD_mono [Infinite K] {J₁ J₂ : TwoSidedIdeal (PolyFun K D n)} (hJ : J₁ ≤ J₂) :
    radD J₁ ≤ radD J₂ := by
  intro f hf
  rw [← SetLike.mem_coe, coe_radD] at hf ⊢
  exact radDSet_mono hJ hf

/-- Passing from `J` to `radD J` preserves the zero locus `zeroLocusD`. -/
@[simp]
theorem zeroLocusD_radD [Infinite K] (J : TwoSidedIdeal (PolyFun K D n)) :
    zeroLocusD (radD J) = zeroLocusD J := by
  rw [← thm_main_a]
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx f hf
    exact hx f (mem_vanishingIdealD_iff.mpr fun _ hy ↦ hy f hf)
  · intro x hx f hf
    exact (mem_vanishingIdealD_iff.mp hf) x hx

/-- Idempotence of `radD`. -/
@[simp]
theorem radD_idem [Infinite K] (J : TwoSidedIdeal (PolyFun K D n)) :
    radD (radD J) = radD J := by
  rw [← thm_main_a, zeroLocusD_radD, thm_main_a]

end TheoremOneA

/-! ### Equality of `Rad_D(J)` and `Rad'_D(J)` when `char(K) ∤ s!` -/

section TheoremOneB

/-- **Equality of the two non-commutative radical sets (general central simple algebras).** For
any field `K`, any finite-dimensional central simple `K`-algebra `D` of degree
`s = TauCeti.Algebra.deg K D` such that `ringChar K` does not divide `s!`, and any two-sided ideal
`J` of `PolyFun K D n`, `radDSet J = radD'Set J`. -/
theorem radDSet_eq_radD'Set {K D : Type*} [Field K] [Ring D] [Algebra K D]
    [Algebra.IsCentral K D] [IsSimpleRing D] [FiniteDimensional K D] {n : ℕ}
    (hchar : ¬ ringChar K ∣ (TauCeti.Algebra.deg K D).factorial)
    (J : TwoSidedIdeal (PolyFun K D n)) :
    radDSet J = radD'Set J := by
  refine Set.Subset.antisymm ?_ (radD'Set_subset_radDSet J)
  rintro f ⟨m, p, d, g, hhom, hqa, hmem⟩
  obtain ⟨l, h, c, hc⟩ := exists_common_pow_linear_combination
    (K := K) (R := Subalgebra.center K (PolyFun K D n))
    (TauCeti.Algebra.deg_pos K D) hchar g
  let q : MvPolynomial (Fin (l + 1)) K := MvPolynomial.linearSubstLast c p
  have hq_hom : q.IsHomogeneous d := MvPolynomial.isHomogeneous_linearSubstLast c hhom
  have hq_qa : q.IsQuasiAnisotropic := hqa.linearSubstLast c
  have harg :
      (Fin.snoc (fun i : Fin m ↦ ∑ j : Fin l, c i j • normFun (h j : PolyFun K D n))
          (normFun f) : Fin (m + 1) → Subalgebra.center K (PolyFun K D n)) =
        Fin.snoc g (normFun f) := by
    funext k
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simp
    · simp only [Fin.snoc_castSucc, normFun_central]
      exact (hc i).symm
  have hev :
      MvPolynomial.aeval (Fin.snoc (fun j : Fin l ↦ normFun (h j : PolyFun K D n)) (normFun f)) q =
        MvPolynomial.aeval (Fin.snoc g (normFun f)) p := by
    rw [MvPolynomial.aeval_linearSubstLast, harg]
  refine ⟨l, q, d, fun j ↦ (h j : PolyFun K D n), hq_hom, hq_qa, ?_⟩
  rw [hev]
  exact hmem

/-- The bundled two-sided ideal `radD' hchar J` of `PolyFun K D n`, defined when `K` is infinite,
`D` is a finite-dimensional central division `K`-algebra of degree `s`, and `¬ ringChar K ∣ s!`. -/
noncomputable def radD' {K D : Type*} [Field K] [DivisionRing D] [Algebra K D]
    [Algebra.IsCentral K D] [FiniteDimensional K D] [Infinite K] {n : ℕ}
    (hchar : ¬ ringChar K ∣ (TauCeti.Algebra.deg K D).factorial)
    (J : TwoSidedIdeal (PolyFun K D n)) : TwoSidedIdeal (PolyFun K D n) :=
  TwoSidedIdeal.mk' (radD'Set J)
    (by
      rw [← radDSet_eq_radD'Set hchar, ← vanishingIdealD_zeroLocusD_eq_radDSet]
      exact (vanishingIdealD (zeroLocusD J)).zero_mem)
    (fun {f g} hf hg ↦ by
      rw [← radDSet_eq_radD'Set hchar, ← vanishingIdealD_zeroLocusD_eq_radDSet] at hf hg ⊢
      exact (vanishingIdealD (zeroLocusD J)).add_mem hf hg)
    (fun {f} hf ↦ by
      rw [← radDSet_eq_radD'Set hchar, ← vanishingIdealD_zeroLocusD_eq_radDSet] at hf ⊢
      exact (vanishingIdealD (zeroLocusD J)).neg_mem hf)
    (fun {f g} hg ↦ by
      rw [← radDSet_eq_radD'Set hchar, ← vanishingIdealD_zeroLocusD_eq_radDSet] at hg ⊢
      exact (vanishingIdealD (zeroLocusD J)).mul_mem_left f g hg)
    (fun {f g} hf ↦ by
      rw [← radDSet_eq_radD'Set hchar, ← vanishingIdealD_zeroLocusD_eq_radDSet] at hf ⊢
      exact (vanishingIdealD (zeroLocusD J)).mul_mem_right f g hf)

/-- Carrier formula for `radD'`. -/
theorem coe_radD' {K D : Type*} [Field K] [DivisionRing D] [Algebra K D]
    [Algebra.IsCentral K D] [FiniteDimensional K D] [Infinite K] {n : ℕ}
    (hchar : ¬ ringChar K ∣ (TauCeti.Algebra.deg K D).factorial)
    (J : TwoSidedIdeal (PolyFun K D n)) :
    (radD' hchar J : Set (PolyFun K D n)) = radD'Set J :=
  TwoSidedIdeal.coe_mk' _ _ _ _ _ _

/-- Membership characterization for `radD'`. -/
@[simp, grind =]
theorem mem_radD'_iff {K D : Type*} [Field K] [DivisionRing D] [Algebra K D]
    [Algebra.IsCentral K D] [FiniteDimensional K D] [Infinite K] {n : ℕ}
    (hchar : ¬ ringChar K ∣ (TauCeti.Algebra.deg K D).factorial)
    {J : TwoSidedIdeal (PolyFun K D n)} {f : PolyFun K D n} :
    f ∈ radD' hchar J ↔
      ∃ (m : ℕ) (p : MvPolynomial (Fin (m + 1)) K) (d : ℕ) (g : Fin m → PolyFun K D n),
        p.IsHomogeneous d ∧ p.IsQuasiAnisotropic ∧
        ((MvPolynomial.aeval (Fin.snoc (fun i ↦ normFun (g i)) (normFun f)) p :
          Subalgebra.center K (PolyFun K D n)) : PolyFun K D n) ∈ J :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ f

/-- **Equality of the two non-commutative radical two-sided ideals.** If `K` is an infinite field,
`D` is a finite-dimensional central division algebra of degree `s` over `K` with
`¬ ringChar K ∣ s!`, and `J` is a two-sided ideal in `PolyFun K D n`, then
`radD J = radD' hchar J`. -/
theorem thm_main_b {K D : Type*} [Field K] [DivisionRing D] [Algebra K D]
    [Algebra.IsCentral K D] [FiniteDimensional K D] [Infinite K] {n : ℕ}
    (hchar : ¬ ringChar K ∣ (TauCeti.Algebra.deg K D).factorial)
    (J : TwoSidedIdeal (PolyFun K D n)) :
    radD J = radD' hchar J :=
  SetLike.coe_injective <| by rw [coe_radD, coe_radD', radDSet_eq_radD'Set hchar]

/-- **Non-commutative Nullstellensatz and radical comparison (combined form).** Let `K` be an
infinite field, `D` be a finite-dimensional central division algebra of degree `s` over `K`, and
`J` be a two-sided ideal in `PolyFun K D n`. Then `vanishingIdealD (zeroLocusD J) = radD J`, and
whenever `¬ ringChar K ∣ s!`, `radD J = radD' hchar J`. -/
theorem thm_main {K D : Type*} [Field K] [DivisionRing D] [Algebra K D]
    [Algebra.IsCentral K D] [FiniteDimensional K D] [Infinite K] {n : ℕ}
    (J : TwoSidedIdeal (PolyFun K D n)) :
    vanishingIdealD (zeroLocusD J) = radD J ∧
      (∀ hchar : ¬ ringChar K ∣ (TauCeti.Algebra.deg K D).factorial, radD J = radD' hchar J) :=
  ⟨thm_main_a J, fun hchar ↦ thm_main_b hchar J⟩

end TheoremOneB

/-! ### Section 4: `$D$-radical` ideals and Proposition 4 -/

section DRadicalIdeals

section GeneralCenter

variable {K D : Type*} [CommRing K] [Ring D] [Algebra K D] {n : ℕ}

/-- A two-sided ideal `J` of `PolyFun K D n` is **$D$-radical** if it equals the vanishing
two-sided ideal of its zero locus: `vanishingIdealD (zeroLocusD J) = J`. -/
def IsDRadical (J : TwoSidedIdeal (PolyFun K D n)) : Prop :=
  vanishingIdealD (zeroLocusD J) = J

/-- Definitional formula for `IsDRadical`. -/
theorem isDRadical_def (J : TwoSidedIdeal (PolyFun K D n)) :
    IsDRadical J = (vanishingIdealD (zeroLocusD J) = J) :=
  rfl

/-- Membership-equality characterization of `IsDRadical`. -/
@[simp, grind =]
theorem isDRadical_iff {J : TwoSidedIdeal (PolyFun K D n)} :
    IsDRadical J ↔ vanishingIdealD (zeroLocusD J) = J :=
  Iff.rfl

/-- For any subset `X : Set (Fin n → D)`, its vanishing two-sided ideal `vanishingIdealD X` is
$D$-radical. -/
theorem isDRadical_vanishingIdealD (X : Set (Fin n → D)) :
    IsDRadical (vanishingIdealD (K := K) (D := D) X) := by
  rw [isDRadical_iff]
  apply le_antisymm
  · intro f hf
    rw [mem_vanishingIdealD_iff] at hf ⊢
    intro a ha
    exact hf a fun g hg ↦ (mem_vanishingIdealD_iff.mp hg) a ha
  · intro f hf
    rw [mem_vanishingIdealD_iff]
    intro a ha
    exact ha f hf

/-- Zero locus in `Fin n → D` of an ideal `I` of the center `Subalgebra.center K (PolyFun K D n)`.
-/
def zeroLocusCenter (I : Ideal (Subalgebra.center K (PolyFun K D n))) : Set (Fin n → D) :=
  {x | ∀ c ∈ I, ((c : PolyFun K D n) : (Fin n → D) → D) x = 0}

/-- Definitional formula for `zeroLocusCenter`. -/
theorem zeroLocusCenter_def (I : Ideal (Subalgebra.center K (PolyFun K D n))) :
    zeroLocusCenter I = {x | ∀ c ∈ I, ((c : PolyFun K D n) : (Fin n → D) → D) x = 0} :=
  rfl

/-- Membership characterization for `zeroLocusCenter`. -/
@[simp, grind =]
theorem mem_zeroLocusCenter_iff {I : Ideal (Subalgebra.center K (PolyFun K D n))}
    {x : Fin n → D} :
    x ∈ zeroLocusCenter I ↔ ∀ c ∈ I, ((c : PolyFun K D n) : (Fin n → D) → D) x = 0 :=
  Iff.rfl

/-- Vanishing ideal in `Subalgebra.center K (PolyFun K D n)` of a subset `X : Set (Fin n → D)`. -/
def vanishingIdealCenter (X : Set (Fin n → D)) : Ideal (Subalgebra.center K (PolyFun K D n)) where
  carrier := {c : Subalgebra.center K (PolyFun K D n) |
    ∀ x ∈ X, ((c : PolyFun K D n) : (Fin n → D) → D) x = 0}
  zero_mem' _ _ := rfl
  add_mem' {a b} ha hb x hx := by
    change ((a : PolyFun K D n) : (Fin n → D) → D) x +
      ((b : PolyFun K D n) : (Fin n → D) → D) x = 0
    rw [ha x hx, hb x hx, add_zero]
  smul_mem' a {b} hb x hx := by
    change ((a : PolyFun K D n) : (Fin n → D) → D) x *
      ((b : PolyFun K D n) : (Fin n → D) → D) x = 0
    rw [hb x hx, mul_zero]

/-- Definitional formula for `vanishingIdealCenter`. -/
theorem vanishingIdealCenter_def (X : Set (Fin n → D)) :
    (vanishingIdealCenter (K := K) (D := D) X :
        Set (Subalgebra.center K (PolyFun K D n))) =
      {c : Subalgebra.center K (PolyFun K D n) |
        ∀ x ∈ X, ((c : PolyFun K D n) : (Fin n → D) → D) x = 0} :=
  rfl

/-- Membership characterization for `vanishingIdealCenter`. -/
@[simp, grind =]
theorem mem_vanishingIdealCenter_iff {X : Set (Fin n → D)}
    {c : Subalgebra.center K (PolyFun K D n)} :
    c ∈ vanishingIdealCenter (K := K) (D := D) X ↔
      ∀ x ∈ X, ((c : PolyFun K D n) : (Fin n → D) → D) x = 0 :=
  Iff.rfl

/-- An ideal `I` of `Subalgebra.center K (PolyFun K D n)` is **$K$-radical** (in the intrinsic
sense on the center $C_{D,n}$) if `vanishingIdealCenter (zeroLocusCenter I) = I`. -/
def IsKRadicalCenter (I : Ideal (Subalgebra.center K (PolyFun K D n))) : Prop :=
  vanishingIdealCenter (zeroLocusCenter I) = I

/-- Definitional formula for `IsKRadicalCenter`. -/
theorem isKRadicalCenter_def (I : Ideal (Subalgebra.center K (PolyFun K D n))) :
    IsKRadicalCenter I = (vanishingIdealCenter (zeroLocusCenter I) = I) :=
  rfl

/-- Equivalence characterization of `IsKRadicalCenter`. -/
@[simp, grind =]
theorem isKRadicalCenter_iff {I : Ideal (Subalgebra.center K (PolyFun K D n))} :
    IsKRadicalCenter I ↔ vanishingIdealCenter (zeroLocusCenter I) = I :=
  Iff.rfl

end GeneralCenter

section DivisionDRadical

variable {K D : Type*} [Field K] [DivisionRing D] [Algebra K D]
  [Algebra.IsCentral K D] [FiniteDimensional K D] {n : ℕ}

/-- Every `radD J` is $D$-radical. -/
theorem isDRadical_radD [Infinite K] (J : TwoSidedIdeal (PolyFun K D n)) :
    IsDRadical (radD J) := by
  rw [isDRadical_iff, thm_main_a, radD_idem]

/-- Over an infinite field `K` and finite-dimensional central division `K`-algebra `D`, a
two-sided ideal `J` of `PolyFun K D n` is $D$-radical if and only if `radD J = J`. -/
theorem isDRadical_iff_radD_eq_self [Infinite K] {J : TwoSidedIdeal (PolyFun K D n)} :
    IsDRadical J ↔ radD J = J := by
  rw [isDRadical_iff, thm_main_a]

end DivisionDRadical

section PropositionThree

variable {K D ι : Type*} [Field K] [Ring D] [Algebra K D]
  [Algebra.IsCentral K D] [IsSimpleRing D] [FiniteDimensional K D] {n : ℕ}

/-- Comparison between intrinsic $K$-radicality on the center $C_{D,n}$ and
`MvPolynomial.IsKRadical` under a coordinate basis `b` over an infinite field `K`. -/
theorem isKRadicalCenter_iff_isKRadical_comap [Fintype ι] [Infinite K]
    (b : Module.Basis ι K D) (I : Ideal (Subalgebra.center K (PolyFun K D n))) :
    IsKRadicalCenter I ↔
      MvPolynomial.IsKRadical (I.comap (centerPolyFunAlgEquiv b).toRingHom) := by
  let I' : Ideal (MvPolynomial (Fin n × ι) K) := I.comap (centerPolyFunAlgEquiv b).toRingHom
  have hinj : Function.Injective (algebraMap K D) := RingHom.injective (algebraMap K D)
  have hzero : zeroLocusCenter I = coordEquiv b ⁻¹' MvPolynomial.zeroLocus K I' := by
    ext a
    rw [mem_zeroLocusCenter_iff, Set.mem_preimage, MvPolynomial.mem_zeroLocus_iff]
    constructor
    · intro ha p hp
      have h0 := ha (centerPolyFunAlgEquiv b p) hp
      rw [centerPolyFunAlgEquiv_apply, ← map_zero (algebraMap K D)] at h0
      simpa [MvPolynomial.aeval_def, MvPolynomial.eval_eq'] using hinj h0
    · intro ha c hc
      obtain ⟨p, rfl⟩ := (centerPolyFunAlgEquiv b).surjective c
      have h0 : MvPolynomial.eval (coordEquiv b a) p = 0 := by
        simpa [MvPolynomial.aeval_def, MvPolynomial.eval_eq'] using ha p hc
      rw [centerPolyFunAlgEquiv_apply, h0, map_zero]
  have hcomap :
      (vanishingIdealCenter (zeroLocusCenter I)).comap (centerPolyFunAlgEquiv b).toRingHom =
        MvPolynomial.vanishingIdeal K (MvPolynomial.zeroLocus K I') := by
    ext p
    rw [Ideal.mem_comap, mem_vanishingIdealCenter_iff, MvPolynomial.mem_vanishingIdeal_iff, hzero]
    constructor
    · intro hp y hy
      have h0 := hp ((coordEquiv b).symm y) (by simpa [Set.mem_preimage] using hy)
      change ((centerPolyFunAlgEquiv b p : PolyFun K D n) : (Fin n → D) → D)
          ((coordEquiv b).symm y) = 0 at h0
      rw [centerPolyFunAlgEquiv_apply, Equiv.apply_symm_apply, ← map_zero (algebraMap K D)] at h0
      simpa [MvPolynomial.aeval_def, MvPolynomial.eval_eq'] using hinj h0
    · intro hp x hx
      have h0 := hp (coordEquiv b x) hx
      have hev : MvPolynomial.eval (coordEquiv b x) p = 0 := by
        simpa [MvPolynomial.aeval_def, MvPolynomial.eval_eq'] using h0
      change ((centerPolyFunAlgEquiv b p : PolyFun K D n) : (Fin n → D) → D) x = 0
      rw [centerPolyFunAlgEquiv_apply, hev, map_zero]
  rw [isKRadicalCenter_iff, MvPolynomial.isKRadical_iff]
  constructor
  · intro h
    rw [← hcomap, h]
  · intro h
    ext c
    obtain ⟨p, rfl⟩ := (centerPolyFunAlgEquiv b).surjective c
    have hiff := SetLike.ext_iff.mp h p
    rw [← hcomap, Ideal.mem_comap, Ideal.mem_comap] at hiff
    exact hiff

/-- **Characterization of $D$-radical ideals (basis-free form).** Over an infinite field `K` and
a finite-dimensional central simple `K`-algebra `D`, a two-sided ideal `J` of `PolyFun K D n` is
$D$-radical if and only if its central contraction `centralContraction J` is $K$-radical in the
center $C_{D,n}$. -/
theorem isDRadical_iff_isKRadicalCenter [Infinite K] (J : TwoSidedIdeal (PolyFun K D n)) :
    IsDRadical J ↔ IsKRadicalCenter (centralContraction J) := by
  have hz : zeroLocusD J = zeroLocusCenter (centralContraction J) :=
    zeroLocusD_eq_zeroLocus_centralContraction J
  rw [isDRadical_iff, isKRadicalCenter_iff]
  constructor
  · intro hJ
    apply le_antisymm
    · intro c hc
      rw [mem_centralContraction_iff, ← hJ, mem_vanishingIdealD_iff]
      intro x hx
      exact mem_vanishingIdealCenter_iff.mp hc x (hz ▸ hx)
    · intro c hc x hx
      have hx' : x ∈ zeroLocusD J := hz ▸ hx
      exact (mem_zeroLocusD_iff.mp hx') c (mem_centralContraction_iff.mp hc)
  · intro hJc
    apply le_antisymm
    · intro f hf
      let b := Module.finBasis K D
      rw [eq_sum_centralPolyAlgHom_coordPoly b f]
      refine sum_mem fun k _ ↦ J.mul_mem_right _ _ ?_
      have hk : centralPolyAlgHom b (coordPoly b f k) ∈
          vanishingIdealCenter (zeroLocusCenter (centralContraction J)) := by
        rw [mem_vanishingIdealCenter_iff, ← hz]
        intro x hx
        have hfx0 : f.1 x = 0 := (mem_vanishingIdealD_iff.mp hf) x hx
        change algebraMap K D (MvPolynomial.eval (coordEquiv b x) (coordPoly b f k)) = 0
        rw [eval_coordPoly, hfx0, map_zero, Finsupp.coe_zero, Pi.zero_apply, map_zero]
      rw [hJc] at hk
      exact (mem_centralContraction_iff).mp hk
    · intro f hf
      rw [mem_vanishingIdealD_iff]
      intro x hx
      exact hx f hf

/-- **Characterization of $D$-radical ideals (coordinate form).** Over an infinite field `K` and
a finite-dimensional central simple `K`-algebra `D` with finite `K`-basis `b`, a two-sided ideal
`J` of `PolyFun K D n` is $D$-radical if and only if `coordContraction b J` is $K$-radical in
`MvPolynomial (Fin n × ι) K`. -/
theorem isDRadical_iff_isKRadical_coordContraction [Fintype ι] [Infinite K]
    (b : Module.Basis ι K D) (J : TwoSidedIdeal (PolyFun K D n)) :
    IsDRadical J ↔ MvPolynomial.IsKRadical (coordContraction b J) :=
  (isDRadical_iff_isKRadicalCenter J).trans
    (isKRadicalCenter_iff_isKRadical_comap b (centralContraction J))

end PropositionThree

end DRadicalIdeals

/-! ### Central contraction restriction counterexample -/

section SectionTwoDiscrepancy

/-- **Counterexample to restricting the auxiliary central parameters $f_1, \dots, f_{m-1}$ to
$J_c$ rather than $C_{D,n}$.** Over $K = \mathbb{R}$, $D = \mathbb{H}$, and $n = 1$ with the
standard basis `b = QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1)`, consider the principal
two-sided ideal `J` generated by $y_{1,0}^2 + 1 \in C_{\mathbb{H}, 1}$. Then
$1 \in \mathrm{Rad}_{\mathbb{H}}(J)$, yet no $m : \mathbb{N}$, homogeneous quasi-anisotropic
$p \in \mathbb{R}[z_0, \dots, z_m]$, and $g_0, \dots, g_{m-1} \in J_c$ satisfy
$p(g_0, \dots, g_{m-1}, N_{\mathbb{H}}(1)) \in J$. -/
theorem section2_proof_jc_counterexample :
    let b := QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1)
    let u : PolyFun ℝ ℍ[ℝ] 1 :=
      (centerPolyFunAlgEquiv (n := 1) b (MvPolynomial.X (0, (0 : Fin 4)) ^ 2 + 1) :
        PolyFun ℝ ℍ[ℝ] 1)
    let J : TwoSidedIdeal (PolyFun ℝ ℍ[ℝ] 1) := TwoSidedIdeal.span {u}
    (1 : PolyFun ℝ ℍ[ℝ] 1) ∈ radD J ∧
      ¬ ∃ (m : ℕ) (p : MvPolynomial (Fin (m + 1)) ℝ) (d : ℕ) (g : Fin m → centralContraction J),
        p.IsHomogeneous d ∧ p.IsQuasiAnisotropic ∧
        ((MvPolynomial.aeval (Fin.snoc (fun i ↦ (g i : Subalgebra.center ℝ (PolyFun ℝ ℍ[ℝ] 1)))
            (normFun (1 : PolyFun ℝ ℍ[ℝ] 1))) p :
          Subalgebra.center ℝ (PolyFun ℝ ℍ[ℝ] 1)) : PolyFun ℝ ℍ[ℝ] 1) ∈ J := by
  classical
  let b := QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1)
  let u : PolyFun ℝ ℍ[ℝ] 1 :=
    (centerPolyFunAlgEquiv (n := 1) b (MvPolynomial.X (0, (0 : Fin 4)) ^ 2 + 1) :
      PolyFun ℝ ℍ[ℝ] 1)
  let J : TwoSidedIdeal (PolyFun ℝ ℍ[ℝ] 1) := TwoSidedIdeal.span {u}
  refine ⟨?_, ?_⟩
  · rw [← SetLike.mem_coe, coe_radD, mem_radDSet_iff_mem_kRadical_coordContraction b,
      MvPolynomial.mem_kRadical_iff]
    refine ⟨1, MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2, 2,
      fun _ ↦ MvPolynomial.X (0, (0 : Fin 4)), ?_, ?_, ?_⟩
    · exact (MvPolynomial.isHomogeneous_X_pow 0 2).add (MvPolynomial.isHomogeneous_X_pow 1 2)
    · intro v hv
      simp only [map_add, map_pow, MvPolynomial.eval_X] at hv
      have h0 : 0 ≤ v 0 ^ 2 := sq_nonneg (v 0)
      have h1 : 0 ≤ v 1 ^ 2 := sq_nonneg (v 1)
      have hv1 : v 1 ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp hv1
    · have haeval :
          MvPolynomial.aeval
              (Fin.snoc (fun _ : Fin 1 ↦ MvPolynomial.X (0, (0 : Fin 4)))
                ((centerPolyFunAlgEquiv (n := 1) b).symm (normFun (1 : PolyFun ℝ ℍ[ℝ] 1))))
              (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) =
            MvPolynomial.X (0, (0 : Fin 4)) ^ 2 + 1 := by
        simp [normFun_one, Fin.snoc]
      rw [haeval, mem_coordContraction_iff]
      exact TwoSidedIdeal.subset_span (Set.mem_singleton u)
  · rintro ⟨m, p, _, g, _, hqa, hmem⟩
    let I₀ : Ideal (MvPolynomial (Fin 1 × Fin 4) ℝ) :=
      Ideal.span {MvPolynomial.X (0, (0 : Fin 4)) ^ 2 + 1}
    let Q := MvPolynomial (Fin 1 × Fin 4) ℝ ⧸ I₀
    let mkQ : MvPolynomial (Fin 1 × Fin 4) ℝ →ₐ[ℝ] Q := Ideal.Quotient.mkₐ ℝ I₀
    let Ψ : PolyFun ℝ ℍ[ℝ] 1 →ₐ[ℝ] Q ⊗[ℝ] ℍ[ℝ] :=
      (Algebra.TensorProduct.map mkQ (AlgHom.id ℝ ℍ[ℝ])).comp
        (polyFunAlgEquivTensor (n := 1) b).symm.toAlgHom
    have hu_ker : u ∈ TwoSidedIdeal.ker Ψ.toRingHom := by
      rw [TwoSidedIdeal.mem_ker]
      have hu_eq : u = polyFunAlgEquivTensor (n := 1) b
          ((MvPolynomial.X (0, (0 : Fin 4)) ^ 2 + 1) ⊗ₜ[ℝ] (1 : ℍ[ℝ])) :=
        (polyFunAlgEquivTensor_tmul_one b _).symm
      change Ψ u = 0
      rw [hu_eq]
      simp only [Ψ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        AlgEquiv.symm_apply_apply, Algebra.TensorProduct.map_tmul]
      have hmk : mkQ (MvPolynomial.X (0, (0 : Fin 4)) ^ 2 + 1) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
      rw [hmk, TensorProduct.zero_tmul]
    have hJle : J ≤ TwoSidedIdeal.ker Ψ.toRingHom :=
      (TwoSidedIdeal.span_le).mpr (Set.singleton_subset_iff.mpr hu_ker)
    let π₀ : Q ⊗[ℝ] ℍ[ℝ] →ₗ[ℝ] Q :=
      (TensorProduct.rid ℝ Q).toLinearMap.comp (LinearMap.lTensor Q (b.coord 0))
    have hcoord_le : coordContraction b J ≤ I₀ := by
      intro q hq
      have hker : Ψ (centerPolyFunAlgEquiv (n := 1) b q : PolyFun ℝ ℍ[ℝ] 1) = 0 :=
        (TwoSidedIdeal.mem_ker Ψ.toRingHom).mp (hJle hq)
      have hq_eq : (centerPolyFunAlgEquiv (n := 1) b q : PolyFun ℝ ℍ[ℝ] 1) =
          polyFunAlgEquivTensor (n := 1) b (q ⊗ₜ[ℝ] (1 : ℍ[ℝ])) :=
        (polyFunAlgEquivTensor_tmul_one b q).symm
      rw [hq_eq] at hker
      simp only [Ψ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        AlgEquiv.symm_apply_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply] at hker
      have hπ : π₀ (mkQ q ⊗ₜ[ℝ] (1 : ℍ[ℝ])) = mkQ q := by
        have hcoord0 : b.coord 0 (1 : ℍ[ℝ]) = 1 := by
          change b.repr (1 : ℍ[ℝ]) 0 = 1
          rw [QuaternionAlgebra.coe_basisOneIJK_repr]
          rfl
        change TensorProduct.rid ℝ Q (mkQ q ⊗ₜ[ℝ] b.coord 0 (1 : ℍ[ℝ])) = mkQ q
        rw [hcoord0, TensorProduct.rid_tmul, one_smul]
      have hmk0 : mkQ q = 0 := by
        rw [← hπ, hker, map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mp hmk0
    let z : Fin 1 × Fin 4 → ℂ := fun v ↦ if v = (0, (0 : Fin 4)) then Complex.I else 0
    have hI₀_ker : ∀ q ∈ I₀, MvPolynomial.aeval z q = 0 := by
      intro q hq
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hq
      have hzero : MvPolynomial.aeval z (MvPolynomial.X (0, (0 : Fin 4)) ^ 2 + 1 :
          MvPolynomial (Fin 1 × Fin 4) ℝ) = 0 := by
        simp [z, Complex.I_sq]
      rw [map_mul, hzero, zero_mul]
    have hg_zero : ∀ i : Fin m,
        MvPolynomial.aeval z ((centerPolyFunAlgEquiv (n := 1) b).symm
          (g i : Subalgebra.center ℝ (PolyFun ℝ ℍ[ℝ] 1))) = 0 := fun i ↦ by
      apply hI₀_ker
      apply hcoord_le
      rw [mem_coordContraction_iff]
      change (((centerPolyFunAlgEquiv b ((centerPolyFunAlgEquiv b).symm
        (g i : Subalgebra.center ℝ (PolyFun ℝ ℍ[ℝ] 1))) :
          Subalgebra.center ℝ (PolyFun ℝ ℍ[ℝ] 1)) : PolyFun ℝ ℍ[ℝ] 1)) ∈ J
      rw [AlgEquiv.apply_symm_apply]
      exact (g i).2
    let v : Fin (m + 1) → MvPolynomial (Fin 1 × Fin 4) ℝ :=
      Fin.snoc (fun i ↦ (centerPolyFunAlgEquiv (n := 1) b).symm
        (g i : Subalgebra.center ℝ (PolyFun ℝ ℍ[ℝ] 1))) (1 : MvPolynomial (Fin 1 × Fin 4) ℝ)
    have hmem_coord : MvPolynomial.aeval v p ∈ coordContraction b J := by
      have heq :
          MvPolynomial.aeval v p =
            (centerPolyFunAlgEquiv (n := 1) b).symm
              (MvPolynomial.aeval (Fin.snoc
                (fun i ↦ (g i : Subalgebra.center ℝ (PolyFun ℝ ℍ[ℝ] 1)))
                (normFun (1 : PolyFun ℝ ℍ[ℝ] 1))) p) := by
        change _ = (((centerPolyFunAlgEquiv (n := 1) b).symm.toAlgHom.comp
          (MvPolynomial.aeval (Fin.snoc
            (fun i ↦ (g i : Subalgebra.center ℝ (PolyFun ℝ ℍ[ℝ] 1)))
            (normFun (1 : PolyFun ℝ ℍ[ℝ] 1))))) p)
        rw [MvPolynomial.comp_aeval]
        congr 1
        ext k
        refine Fin.lastCases ?_ (fun i ↦ ?_) k
        · simp [v, normFun_one]
        · simp [v]
      rw [heq, mem_coordContraction_iff]
      change (((centerPolyFunAlgEquiv b ((centerPolyFunAlgEquiv b).symm
        (MvPolynomial.aeval (Fin.snoc (fun i ↦ (g i : Subalgebra.center ℝ (PolyFun ℝ ℍ[ℝ] 1)))
          (normFun (1 : PolyFun ℝ ℍ[ℝ] 1))) p)) :
            Subalgebra.center ℝ (PolyFun ℝ ℍ[ℝ] 1)) : PolyFun ℝ ℍ[ℝ] 1)) ∈ J
      rw [AlgEquiv.apply_symm_apply]
      exact hmem
    have hpz0 := hI₀_ker _ (hcoord_le hmem_coord)
    change ((MvPolynomial.aeval z).comp (MvPolynomial.aeval v)) p = 0 at hpz0
    rw [MvPolynomial.comp_aeval] at hpz0
    let w : Fin (m + 1) → ℝ := Fin.snoc (fun _ : Fin m ↦ (0 : ℝ)) (1 : ℝ)
    have hfn : (fun k : Fin (m + 1) ↦ MvPolynomial.aeval z (v k)) =
        fun k ↦ algebraMap ℝ ℂ (w k) := by
      ext k
      refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · simp [v, w]
      · simpa [v, w] using hg_zero i
    rw [hfn] at hpz0
    have hring : (algebraMap ℝ ℂ).comp (MvPolynomial.eval w) =
        (MvPolynomial.aeval (fun k ↦ algebraMap ℝ ℂ (w k))).toRingHom := by
      apply MvPolynomial.ringHom_ext <;> simp
    have hp_alg : algebraMap ℝ ℂ (MvPolynomial.eval w p) = 0 :=
      (RingHom.congr_fun hring p).trans hpz0
    have hp0 : MvPolynomial.eval w p = 0 :=
      RingHom.injective (algebraMap ℝ ℂ) (by simpa using hp_alg)
    have hone0 := hqa _ hp0
    simp only [w, Fin.snoc_last] at hone0
    exact one_ne_zero hone0

end SectionTwoDiscrepancy

end Papers.arxiv_2108_03306
