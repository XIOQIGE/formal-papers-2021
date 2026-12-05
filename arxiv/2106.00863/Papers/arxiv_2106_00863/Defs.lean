module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tohru Koma, "Bose-Einstein Condensation for
   Lattice Bosons", arXiv:2106.00863 (v1), https://arxiv.org/abs/2106.00863. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.DiscreteTorus
public import PaperLib.Analysis.SymmetricFock.CreationAnnihilation

/-!
# Periodic Hypercubic Lattice and Bosonic Fock-Core Creation/Annihilation Algebra

Formalizes the $d$-dimensional periodic hypercubic lattice $\Lambda = (\mathbb{Z}/L\mathbb{Z})^d$,
its wrap-around Lee distance and nearest-neighbor pairs, single-boson position and Fourier basis
states, the finite-particle bosonic Fock core and $N$-boson symmetric Hilbert sectors, and the
creation, annihilation, and site occupation-number operators obeying the canonical commutation
relations from Tohru Koma, *Bose-Einstein Condensation for Lattice Bosons* (`arXiv:2106.00863v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_00863.LatticeSite`, `Papers.arxiv_2106_00863.SingleBosonSpace`,
  `Papers.arxiv_2106_00863.FockCore`, `Papers.arxiv_2106_00863.BosonSector`:
  periodic hypercubic lattice, single-particle Hilbert space, finite-particle bosonic Fock core,
  and complete $N$-boson symmetric Hilbert sector.
* `Papers.arxiv_2106_00863.leeDist1D`, `Papers.arxiv_2106_00863.torusDist`,
  `Papers.arxiv_2106_00863.nearestNeighborPairs`: periodic lattice Lee distance $|x - y|$ and
  ordered nearest-neighbor site pairs.
* `Papers.arxiv_2106_00863.siteBasisVec`, `Papers.arxiv_2106_00863.momBasisVec`,
  `Papers.arxiv_2106_00863.sectorToCore`: position and plane-wave orthonormal basis vectors and
  isometric embedding of the $N$-boson sector into `FockCore`.
* `Papers.arxiv_2106_00863.annihilCore`, `Papers.arxiv_2106_00863.createCore`,
  `Papers.arxiv_2106_00863.aSite`, `Papers.arxiv_2106_00863.aSiteDag`,
  `Papers.arxiv_2106_00863.numberSite`, `Papers.arxiv_2106_00863.totalNumberOp`:
  bosonic creation, annihilation, site-number, and total-number operators on `FockCore`, with
  exact canonical commutation relations (`commutator_aSite_aSiteDag`, `commutator_aSite_aSite`,
  `commutator_aSiteDag_aSiteDag`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2106.00863v1`),
`` (`main.tex:88–103`), including the periodic hypercubic lattice setup
and the bosonic canonical commutation relations (`main.tex:99–101`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_00863

open Complex SymmetricFock
open scoped BigOperators ComplexConjugate InnerProductSpace

/-! ### 1. Periodic Hypercubic Lattice and Nearest-Neighbor Geometry -/

/-- Sites of the $d$-dimensional periodic hypercubic lattice $\Lambda = (\mathbb{Z}/L\mathbb{Z})^d$
of linear size $L$. -/
abbrev LatticeSite (d L : ℕ) : Type := Fin d → ZMod L

/-- Single-boson Hilbert space $\ell^2(\Lambda)$ on the $d$-dimensional periodic hypercubic lattice
$\Lambda = (\mathbb{Z}/L\mathbb{Z})^d$. -/
abbrev SingleBosonSpace (d L : ℕ) : Type := EuclideanSpace ℂ (LatticeSite d L)

/-- Dense finite-particle bosonic Fock core $\mathcal{F}_{\mathrm{fin}}(\ell^2(\Lambda))$ on which
polynomials in creation and annihilation operators act as everywhere-defined linear endomorphisms.
-/
abbrev FockCore (d L : ℕ) [NeZero L] : Type :=
  SymmetricFock.FiniteParticleSubmodule (SingleBosonSpace d L)

/-- Complete $N$-boson symmetric Hilbert sector $\mathcal{H}_N = \ell^2(\Lambda)^{\vee N}$. -/
abbrev BosonSector (d L : ℕ) [NeZero L] (N : ℕ) : Type :=
  SymmetricFock.SymSector (SingleBosonSpace d L) N

/-- One-dimensional Lee distance on `ZMod L`, measuring shortest wrap-around distance to `0`. -/
def leeDist1D {L : ℕ} (z : ZMod L) : ℕ :=
  min z.val (L - z.val)

theorem leeDist1D_def {L : ℕ} (z : ZMod L) : leeDist1D z = min z.val (L - z.val) := by rfl

@[simp] theorem leeDist1D_zero (L : ℕ) : leeDist1D (0 : ZMod L) = 0 := by
  simp [leeDist1D]

theorem leeDist1D_neg {L : ℕ} [NeZero L] (z : ZMod L) : leeDist1D (-z) = leeDist1D z := by
  by_cases hz : z = 0
  · subst hz; simp
  · have hlt : z.val < L := z.val_lt
    have hneg : (-z).val = L - z.val := by
      rw [ZMod.neg_val]
      simp [hz]
    rw [leeDist1D, leeDist1D, hneg, Nat.sub_sub_self hlt.le, min_comm]

theorem leeDist1D_eq_zero_iff {L : ℕ} [NeZero L] (z : ZMod L) :
    leeDist1D z = 0 ↔ z = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ leeDist1D_zero L⟩
  have hlt : z.val < L := z.val_lt
  rw [leeDist1D, min_eq_iff] at h
  rcases h with ⟨h0, _⟩ | ⟨h0, _⟩
  · exact (ZMod.val_eq_zero z).mp h0
  · omega

theorem leeDist1D_eq_one_iff {L : ℕ} [NeZero L] (z : ZMod L) :
    leeDist1D z = 1 ↔ 2 ≤ L ∧ (z = 1 ∨ z = -1) := by
  constructor
  · intro h
    have hlt : z.val < L := z.val_lt
    rw [leeDist1D, min_eq_iff] at h
    rcases h with ⟨hv, hle⟩ | ⟨hv, hle⟩
    · refine ⟨by omega, Or.inl ?_⟩
      have hcast : (z.val : ZMod L) = (1 : ℕ) := by rw [hv]
      simpa using hcast
    · refine ⟨by omega, Or.inr ?_⟩
      have hval : z.val = L - 1 := by omega
      have hcast : (z + 1 : ZMod L).val = 0 := by
        have h1 : (1 : ZMod L).val = 1 := ZMod.val_one'' (by omega)
        rw [ZMod.val_add, hval, h1, Nat.sub_add_cancel (by omega), Nat.mod_self]
      have hz1 : z + 1 = 0 := (ZMod.val_eq_zero (z + 1)).mp hcast
      exact eq_neg_of_add_eq_zero_left hz1
  · rintro ⟨hL, rfl | rfl⟩
    · have h1 : (1 : ZMod L).val = 1 := ZMod.val_one'' (by omega)
      rw [leeDist1D, h1]; omega
    · rw [leeDist1D_neg]
      have h1 : (1 : ZMod L).val = 1 := ZMod.val_one'' (by omega)
      rw [leeDist1D, h1]; omega

/-- Periodic $\ell^1$ (graph/Lee) distance $|x - y|$ on the $d$-dimensional torus
`LatticeSite d L`. -/
def torusDist {d L : ℕ} (x y : LatticeSite d L) : ℕ :=
  ∑ i : Fin d, leeDist1D (x i - y i)

theorem torusDist_def {d L : ℕ} (x y : LatticeSite d L) :
    torusDist x y = ∑ i : Fin d, leeDist1D (x i - y i) := by rfl

@[simp] theorem torusDist_self {d L : ℕ} (x : LatticeSite d L) :
    torusDist x x = 0 := by
  simp [torusDist]

theorem torusDist_comm {d L : ℕ} [NeZero L] (x y : LatticeSite d L) :
    torusDist x y = torusDist y x := by
  simp only [torusDist]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← neg_sub (y i) (x i), leeDist1D_neg]

theorem ne_of_torusDist_eq_one {d L : ℕ} {x y : LatticeSite d L}
    (h : torusDist x y = 1) : x ≠ y := by
  rintro rfl
  simp at h

/-- Ordered nearest-neighbor site pairs `{(x, y) ∈ Λ × Λ | |x - y| = 1}` on the periodic
hypercubic lattice. -/
def nearestNeighborPairs (d L : ℕ) [NeZero L] : Finset (LatticeSite d L × LatticeSite d L) :=
  Finset.univ.filter fun p ↦ torusDist p.1 p.2 = 1

theorem nearestNeighborPairs_def (d L : ℕ) [NeZero L] :
    nearestNeighborPairs d L = Finset.univ.filter fun p ↦ torusDist p.1 p.2 = 1 := by rfl

@[simp] theorem mem_nearestNeighborPairs_iff {d L : ℕ} [NeZero L]
    {p : LatticeSite d L × LatticeSite d L} :
    p ∈ nearestNeighborPairs d L ↔ torusDist p.1 p.2 = 1 := by
  simp [nearestNeighborPairs]

theorem torusDist_eq_one_iff {d L : ℕ} [NeZero L] {x y : LatticeSite d L} :
    torusDist x y = 1 ↔
      2 ≤ L ∧ ∃ i : Fin d, y = x + Pi.single i 1 ∨ y = x - Pi.single i 1 := by
  classical
  constructor
  · intro h
    have hex : ∃ i ∈ (Finset.univ : Finset (Fin d)),
        0 < leeDist1D (x i - y i) := by
      by_contra! hall
      have h0 : ∑ i : Fin d, leeDist1D (x i - y i) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ Nat.le_zero.mp (hall i hi)
      rw [torusDist] at h; omega
    rcases hex with ⟨i, _, hi_pos⟩
    have hrest : ∀ j : Fin d, j ≠ i → leeDist1D (x j - y j) = 0 := by
      intro j hji
      by_contra hj_ne
      have hj_pos : 1 ≤ leeDist1D (x j - y j) := Nat.pos_of_ne_zero hj_ne
      have hsum : 2 ≤ torusDist x y := by
        rw [torusDist, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]
        omega
      omega
    have hi_eq : leeDist1D (x i - y i) = 1 := by
      have hsum : torusDist x y = leeDist1D (x i - y i) := by
        rw [torusDist, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have h0 : ∑ j ∈ Finset.univ.erase i, leeDist1D (x j - y j) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ hrest j (Finset.mem_erase.mp hj).1
        omega
      omega
    obtain ⟨hL, hi_cases⟩ := (leeDist1D_eq_one_iff (x i - y i)).mp hi_eq
    refine ⟨hL, i, ?_⟩
    have hcoord : ∀ j : Fin d, j ≠ i → y j = x j := fun j hji ↦
      (sub_eq_zero.mp ((leeDist1D_eq_zero_iff (x j - y j)).mp (hrest j hji))).symm
    rcases hi_cases with h1 | hm1
    · right
      ext j
      by_cases hji : j = i
      · subst hji
        simp only [Pi.sub_apply, Pi.single_eq_same]
        linear_combination -h1
      · simp [Pi.single_eq_of_ne hji, hcoord j hji]
    · left
      ext j
      by_cases hji : j = i
      · subst hji
        simp only [Pi.add_apply, Pi.single_eq_same]
        linear_combination -hm1
      · simp [Pi.single_eq_of_ne hji, hcoord j hji]
  · rintro ⟨hL, i, rfl | rfl⟩
    · rw [torusDist, Finset.sum_eq_single i]
      · simp only [Pi.add_apply, Pi.single_eq_same, sub_add_cancel_left]
        exact (leeDist1D_eq_one_iff (-1 : ZMod L)).mpr ⟨hL, Or.inr rfl⟩
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · rw [torusDist, Finset.sum_eq_single i]
      · simp only [Pi.sub_apply, Pi.single_eq_same, sub_sub_cancel]
        exact (leeDist1D_eq_one_iff (1 : ZMod L)).mpr ⟨hL, Or.inl rfl⟩
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi

/-! ### 2. Single-Boson Basis States and Fock-Core Creation/Annihilation Algebra -/

/-- Position-basis state $\delta_x \in \ell^2(\Lambda)$ localized at site $x \in \Lambda$. -/
def siteBasisVec (d L : ℕ) [NeZero L] (x : LatticeSite d L) : SingleBosonSpace d L :=
  EuclideanSpace.basisFun (LatticeSite d L) ℂ x

theorem siteBasisVec_def (d L : ℕ) [NeZero L] (x : LatticeSite d L) :
    siteBasisVec d L x = EuclideanSpace.basisFun (LatticeSite d L) ℂ x := by rfl

@[simp] theorem inner_siteBasisVec (d L : ℕ) [NeZero L] (x y : LatticeSite d L) :
    ⟪siteBasisVec d L x, siteBasisVec d L y⟫_ℂ = if x = y then 1 else 0 :=
  (EuclideanSpace.basisFun (LatticeSite d L) ℂ).inner_eq_ite x y

@[simp] theorem siteBasisVec_apply (d L : ℕ) [NeZero L] (x y : LatticeSite d L) :
    siteBasisVec d L x y = if y = x then 1 else 0 := by
  rw [← EuclideanSpace.basisFun_inner, ← siteBasisVec_def, inner_siteBasisVec]

@[simp] theorem norm_siteBasisVec (d L : ℕ) [NeZero L] (x : LatticeSite d L) :
    ‖siteBasisVec d L x‖ = 1 :=
  (EuclideanSpace.basisFun (LatticeSite d L) ℂ).orthonormal.1 x

theorem singleBoson_eq_sum_siteBasisVec {d L : ℕ} [NeZero L] (f : SingleBosonSpace d L) :
    f = ∑ x : LatticeSite d L, f x • siteBasisVec d L x := by
  have h := (EuclideanSpace.basisFun (LatticeSite d L) ℂ).sum_repr f
  simp only [EuclideanSpace.basisFun_repr, ← siteBasisVec_def] at h
  exact h.symm

/-- Plane-wave momentum basis state $\phi_k(x) = |\Lambda|^{-1/2} e^{i k \cdot x}$ in
$\ell^2(\Lambda)$, given by `ZMod.piFourierBasis`. -/
def momBasisVec (d L : ℕ) [NeZero L] (k : LatticeSite d L) : SingleBosonSpace d L :=
  ZMod.piFourierBasis (Fin d) L k

theorem momBasisVec_def (d L : ℕ) [NeZero L] (k : LatticeSite d L) :
    momBasisVec d L k = ZMod.piFourierBasis (Fin d) L k := by rfl

@[simp] theorem momBasisVec_apply (d L : ℕ) [NeZero L] (k x : LatticeSite d L) :
    momBasisVec d L k x =
      ((Real.sqrt (Fintype.card (LatticeSite d L)) : ℝ) : ℂ)⁻¹ * ZMod.piAddChar L x k :=
  ZMod.piFourierBasis_apply k x

@[simp] theorem inner_momBasisVec (d L : ℕ) [NeZero L] (k q : LatticeSite d L) :
    ⟪momBasisVec d L k, momBasisVec d L q⟫_ℂ = if k = q then 1 else 0 :=
  (ZMod.piFourierBasis (Fin d) L).inner_eq_ite k q

@[simp] theorem norm_momBasisVec (d L : ℕ) [NeZero L] (k : LatticeSite d L) :
    ‖momBasisVec d L k‖ = 1 :=
  (ZMod.piFourierBasis (Fin d) L).orthonormal.1 k

/-- Isometric inclusion of the $N$-boson Hilbert sector `BosonSector d L N` into `FockCore d L`. -/
def sectorToCore (d L : ℕ) [NeZero L] (N : ℕ) : BosonSector d L N →ₗᵢ[ℂ] FockCore d L where
  toFun ψ := ⟨SymmetricFock.sectorIncl N ψ,
    SymmetricFock.sectorIncl_mem_finiteParticleSubmodule N ψ⟩
  map_add' ψ φ := Subtype.ext ((SymmetricFock.sectorIncl N).map_add ψ φ)
  map_smul' c ψ := Subtype.ext ((SymmetricFock.sectorIncl N).map_smul c ψ)
  norm_map' ψ := (SymmetricFock.sectorIncl N).norm_map ψ

theorem sectorToCore_def (d L : ℕ) [NeZero L] (N : ℕ) (ψ : BosonSector d L N) :
    (sectorToCore d L N ψ : SymFock (SingleBosonSpace d L)) =
      SymmetricFock.sectorIncl N ψ := by rfl

@[simp] theorem sectorToCore_apply_same (d L : ℕ) [NeZero L] (N : ℕ) (ψ : BosonSector d L N) :
    (sectorToCore d L N ψ : SymFock (SingleBosonSpace d L)) N = ψ :=
  SymmetricFock.sectorIncl_apply_same N ψ

theorem sectorToCore_apply_of_ne (d L : ℕ) [NeZero L] {N M : ℕ} (h : M ≠ N)
    (ψ : BosonSector d L N) :
    (sectorToCore d L N ψ : SymFock (SingleBosonSpace d L)) M = 0 :=
  SymmetricFock.sectorIncl_apply_of_ne h ψ

theorem inner_sectorToCore_left (d L : ℕ) [NeZero L] (N : ℕ) (ψ : BosonSector d L N)
    (Ψ : FockCore d L) :
    ⟪sectorToCore d L N ψ, Ψ⟫_ℂ = ⟪ψ, (Ψ : SymFock (SingleBosonSpace d L)) N⟫_ℂ :=
  SymmetricFock.inner_sectorIncl_left N ψ Ψ.1

theorem inner_sectorToCore_right (d L : ℕ) [NeZero L] (N : ℕ) (ψ : BosonSector d L N)
    (Ψ : FockCore d L) :
    ⟪Ψ, sectorToCore d L N ψ⟫_ℂ = ⟪(Ψ : SymFock (SingleBosonSpace d L)) N, ψ⟫_ℂ :=
  SymmetricFock.inner_sectorIncl_right N ψ Ψ.1

private lemma fockCore_mem_numberOp_domain {d L : ℕ} [NeZero L] (Ψ : FockCore d L) :
    (Ψ : SymFock (SingleBosonSpace d L)) ∈
      (SymmetricFock.numberOp (H := SingleBosonSpace d L)).domain := by
  rw [SymmetricFock.mem_numberOp_domain_iff]
  refine summable_of_ne_finset_zero (s := Ψ.2.toFinset) fun n hn ↦ ?_
  have h0 : (Ψ : SymFock (SingleBosonSpace d L)) n = 0 := by
    by_contra hne
    exact hn (Ψ.2.mem_toFinset.mpr hne)
  simp [h0]

private lemma fockCore_mem_numberOpSqrt_domain {d L : ℕ} [NeZero L] (Ψ : FockCore d L) :
    (Ψ : SymFock (SingleBosonSpace d L)) ∈
      (SymmetricFock.numberOpSqrt (H := SingleBosonSpace d L)).domain :=
  SymmetricFock.numberOp_domain_le_numberOpSqrt_domain (fockCore_mem_numberOp_domain Ψ)

private lemma annihilOp_mem_fockCore {d L : ℕ} [NeZero L] (f : SingleBosonSpace d L)
    (Ψ : FockCore d L) :
    SymmetricFock.annihilOp f ⟨Ψ.1, fockCore_mem_numberOpSqrt_domain Ψ⟩ ∈
      SymmetricFock.FiniteParticleSubmodule (SingleBosonSpace d L) := by
  refine (Ψ.2.preimage Nat.succ_injective.injOn).subset fun n hn (h0 : Ψ.1 n.succ = 0) ↦ hn ?_
  change SymmetricFock.annihilSector n f (Ψ.1 (n + 1)) = 0
  rw [show Ψ.1 (n + 1) = 0 from h0, map_zero]

private lemma createOp_mem_fockCore {d L : ℕ} [NeZero L] (f : SingleBosonSpace d L)
    (Ψ : FockCore d L) :
    SymmetricFock.createOp f ⟨Ψ.1, fockCore_mem_numberOpSqrt_domain Ψ⟩ ∈
      SymmetricFock.FiniteParticleSubmodule (SingleBosonSpace d L) := by
  refine (Ψ.2.image Nat.succ).subset fun n hn ↦ ?_
  cases n with
  | zero => exact absurd (SymmetricFock.createOp_apply_zero f _) hn
  | succ m =>
    refine ⟨m, fun (h0 : Ψ.1 m = 0) ↦ hn ?_, rfl⟩
    change SymmetricFock.createSector m f (Ψ.1 m) = 0
    rw [h0, map_zero]

/-- Bosonic annihilation endomorphism $a(f)$ on `FockCore d L` associated with a single-particle
wavefunction $f \in \ell^2(\Lambda)$ (conjugate-linear in $f$). -/
def annihilCore {d L : ℕ} [NeZero L] (f : SingleBosonSpace d L) :
    Module.End ℂ (FockCore d L) where
  toFun Ψ := ⟨SymmetricFock.annihilOp f ⟨Ψ.1, fockCore_mem_numberOpSqrt_domain Ψ⟩,
    annihilOp_mem_fockCore f Ψ⟩
  map_add' Ψ Φ := Subtype.ext <| lp.ext <| funext fun n ↦
    map_add (SymmetricFock.annihilSector n f) (Ψ.1 (n + 1)) (Φ.1 (n + 1))
  map_smul' c Ψ := Subtype.ext <| lp.ext <| funext fun n ↦
    map_smul (SymmetricFock.annihilSector n f) c (Ψ.1 (n + 1))

/-- Bosonic creation endomorphism $a^\dagger(f)$ on `FockCore d L` associated with a
single-particle wavefunction $f \in \ell^2(\Lambda)$ (complex-linear in $f$). -/
def createCore {d L : ℕ} [NeZero L] (f : SingleBosonSpace d L) :
    Module.End ℂ (FockCore d L) where
  toFun Ψ := ⟨SymmetricFock.createOp f ⟨Ψ.1, fockCore_mem_numberOpSqrt_domain Ψ⟩,
    createOp_mem_fockCore f Ψ⟩
  map_add' Ψ Φ := Subtype.ext <| lp.ext <| funext fun n ↦ by
    cases n with
    | zero => simp
    | succ m =>
      change SymmetricFock.createSector m f ((Ψ.1 + Φ.1) m) =
        SymmetricFock.createSector m f (Ψ.1 m) + SymmetricFock.createSector m f (Φ.1 m)
      exact map_add (SymmetricFock.createSector m f) (Ψ.1 m) (Φ.1 m)
  map_smul' c Ψ := Subtype.ext <| lp.ext <| funext fun n ↦ by
    cases n with
    | zero => simp
    | succ m =>
      change SymmetricFock.createSector m f ((c • Ψ.1) m) =
        c • SymmetricFock.createSector m f (Ψ.1 m)
      exact map_smul (SymmetricFock.createSector m f) c (Ψ.1 m)

@[simp] theorem annihilCore_sector_apply {d L : ℕ} [NeZero L] (f : SingleBosonSpace d L)
    (Ψ : FockCore d L) (n : ℕ) :
    (annihilCore f Ψ : SymFock (SingleBosonSpace d L)) n =
      SymmetricFock.annihilSector n f ((Ψ : SymFock (SingleBosonSpace d L)) (n + 1)) := by rfl

@[simp] theorem createCore_sector_zero {d L : ℕ} [NeZero L] (f : SingleBosonSpace d L)
    (Ψ : FockCore d L) :
    (createCore f Ψ : SymFock (SingleBosonSpace d L)) 0 = 0 := by rfl

@[simp] theorem createCore_sector_succ {d L : ℕ} [NeZero L] (f : SingleBosonSpace d L)
    (Ψ : FockCore d L) (n : ℕ) :
    (createCore f Ψ : SymFock (SingleBosonSpace d L)) (n + 1) =
      SymmetricFock.createSector n f ((Ψ : SymFock (SingleBosonSpace d L)) n) := by rfl

@[simp] theorem annihilCore_zero {d L : ℕ} [NeZero L] :
    annihilCore (0 : SingleBosonSpace d L) = 0 := by
  ext Ψ : 1; apply Subtype.ext; refine lp.ext (funext fun n ↦ ?_)
  simp [SymmetricFock.annihilSector_zero_vec]

theorem annihilCore_add {d L : ℕ} [NeZero L] (f g : SingleBosonSpace d L) :
    annihilCore (f + g) = annihilCore f + annihilCore g := by
  ext Ψ : 1; apply Subtype.ext; refine lp.ext (funext fun n ↦ ?_)
  change SymmetricFock.annihilSector n (f + g) (Ψ.1 (n + 1)) =
    SymmetricFock.annihilSector n f (Ψ.1 (n + 1)) + SymmetricFock.annihilSector n g (Ψ.1 (n + 1))
  rw [SymmetricFock.annihilSector_add_vec, add_apply]

theorem annihilCore_smul {d L : ℕ} [NeZero L] (c : ℂ) (f : SingleBosonSpace d L) :
    annihilCore (c • f) = conj c • annihilCore f := by
  ext Ψ : 1; apply Subtype.ext; refine lp.ext (funext fun n ↦ ?_)
  change SymmetricFock.annihilSector n (c • f) (Ψ.1 (n + 1)) =
    conj c • SymmetricFock.annihilSector n f (Ψ.1 (n + 1))
  rw [SymmetricFock.annihilSector_smul_vec, smul_apply]

theorem annihilCore_sum {d L : ℕ} [NeZero L] {ι : Type*} (s : Finset ι)
    (f : ι → SingleBosonSpace d L) :
    annihilCore (∑ i ∈ s, f i) = ∑ i ∈ s, annihilCore (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, annihilCore_add, ih, Finset.sum_insert ha]

@[simp] theorem createCore_zero {d L : ℕ} [NeZero L] :
    createCore (0 : SingleBosonSpace d L) = 0 := by
  ext Ψ : 1; apply Subtype.ext; refine lp.ext (funext fun n ↦ ?_)
  cases n with
  | zero => simp
  | succ m => simp [SymmetricFock.createSector_zero_vec]

theorem createCore_add {d L : ℕ} [NeZero L] (f g : SingleBosonSpace d L) :
    createCore (f + g) = createCore f + createCore g := by
  ext Ψ : 1; apply Subtype.ext; refine lp.ext (funext fun n ↦ ?_)
  cases n with
  | zero =>
    change (0 : BosonSector d L 0) = (createCore f Ψ).1 0 + (createCore g Ψ).1 0
    simp
  | succ m =>
    change SymmetricFock.createSector m (f + g) (Ψ.1 m) =
      SymmetricFock.createSector m f (Ψ.1 m) + SymmetricFock.createSector m g (Ψ.1 m)
    rw [SymmetricFock.createSector_add_vec, add_apply]

theorem createCore_smul {d L : ℕ} [NeZero L] (c : ℂ) (f : SingleBosonSpace d L) :
    createCore (c • f) = c • createCore f := by
  ext Ψ : 1; apply Subtype.ext; refine lp.ext (funext fun n ↦ ?_)
  cases n with
  | zero =>
    change (0 : BosonSector d L 0) = c • (createCore f Ψ).1 0
    simp
  | succ m =>
    change SymmetricFock.createSector m (c • f) (Ψ.1 m) =
      c • SymmetricFock.createSector m f (Ψ.1 m)
    rw [SymmetricFock.createSector_smul_vec, smul_apply]

theorem createCore_sum {d L : ℕ} [NeZero L] {ι : Type*} (s : Finset ι)
    (f : ι → SingleBosonSpace d L) :
    createCore (∑ i ∈ s, f i) = ∑ i ∈ s, createCore (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, createCore_add, ih, Finset.sum_insert ha]

/-- Formal adjointness between `createCore f` and `annihilCore f` on `FockCore d L`. -/
theorem inner_createCore_left {d L : ℕ} [NeZero L] (f : SingleBosonSpace d L)
    (Ψ Φ : FockCore d L) :
    ⟪createCore f Ψ, Φ⟫_ℂ = ⟪Ψ, annihilCore f Φ⟫_ℂ :=
  SymmetricFock.createOp_isFormalAdjoint_annihilOp f
    ⟨Ψ.1, fockCore_mem_numberOpSqrt_domain Ψ⟩ ⟨Φ.1, fockCore_mem_numberOpSqrt_domain Φ⟩

theorem inner_annihilCore_left {d L : ℕ} [NeZero L] (f : SingleBosonSpace d L)
    (Ψ Φ : FockCore d L) :
    ⟪annihilCore f Ψ, Φ⟫_ℂ = ⟪Ψ, createCore f Φ⟫_ℂ :=
  SymmetricFock.inner_annihilOp_eq_inner_createOp f
    ⟨Ψ.1, fockCore_mem_numberOpSqrt_domain Ψ⟩ ⟨Φ.1, fockCore_mem_numberOpSqrt_domain Φ⟩

/-- Exact bosonic canonical commutation relation $[a(f), a^\dagger(g)] = \langle f, g\rangle 1$
on `FockCore d L`. -/
theorem annihilCore_mul_createCore_sub {d L : ℕ} [NeZero L] (f g : SingleBosonSpace d L) :
    annihilCore f * createCore g - createCore g * annihilCore f = ⟪f, g⟫_ℂ • 1 := by
  ext Ψ : 1; apply Subtype.ext
  exact SymmetricFock.annihilOp_createOp_sub_createOp_annihilOp f g
    (fockCore_mem_numberOp_domain Ψ)

/-- Annihilation operators commute: $[a(f), a(g)] = 0$. -/
theorem annihilCore_mul_comm {d L : ℕ} [NeZero L] (f g : SingleBosonSpace d L) :
    annihilCore f * annihilCore g = annihilCore g * annihilCore f := by
  ext Ψ : 1; apply Subtype.ext
  exact SymmetricFock.annihilOp_comm_on_numberOp_domain f g (fockCore_mem_numberOp_domain Ψ)

/-- Creation operators commute: $[a^\dagger(f), a^\dagger(g)] = 0$. -/
theorem createCore_mul_comm {d L : ℕ} [NeZero L] (f g : SingleBosonSpace d L) :
    createCore f * createCore g = createCore g * createCore f := by
  ext Ψ : 1; apply Subtype.ext
  exact SymmetricFock.createOp_comm_on_numberOp_domain f g (fockCore_mem_numberOp_domain Ψ)

@[simp] theorem annihilCore_sectorToCore_zero {d L : ℕ} [NeZero L] (f : SingleBosonSpace d L)
    (ψ : BosonSector d L 0) :
    annihilCore f (sectorToCore d L 0 ψ) = 0 := by
  apply Subtype.ext; refine lp.ext (funext fun n ↦ ?_)
  change SymmetricFock.annihilSector n f ((sectorToCore d L 0 ψ).1 (n + 1)) = 0
  rw [sectorToCore_apply_of_ne d L (Nat.succ_ne_zero n), map_zero]

@[simp] theorem annihilCore_sectorToCore_succ {d L : ℕ} [NeZero L] (f : SingleBosonSpace d L)
    (m : ℕ) (ψ : BosonSector d L (m + 1)) :
    annihilCore f (sectorToCore d L (m + 1) ψ) =
      sectorToCore d L m (SymmetricFock.annihilSector m f ψ) := by
  apply Subtype.ext; refine lp.ext (funext fun n ↦ ?_)
  change SymmetricFock.annihilSector n f ((sectorToCore d L (m + 1) ψ).1 (n + 1)) =
    (sectorToCore d L m (SymmetricFock.annihilSector m f ψ)).1 n
  by_cases hnm : n = m
  · subst hnm; simp
  · rw [sectorToCore_apply_of_ne d L (Nat.succ_ne_succ_iff.mpr hnm), map_zero,
      sectorToCore_apply_of_ne d L hnm]

@[simp] theorem createCore_sectorToCore {d L : ℕ} [NeZero L] (f : SingleBosonSpace d L) (n : ℕ)
    (ψ : BosonSector d L n) :
    createCore f (sectorToCore d L n ψ) =
      sectorToCore d L (n + 1) (SymmetricFock.createSector n f ψ) := by
  apply Subtype.ext; refine lp.ext (funext fun k ↦ ?_)
  cases k with
  | zero =>
    change (0 : BosonSector d L 0) =
      (sectorToCore d L (n + 1) (SymmetricFock.createSector n f ψ)).1 0
    rw [sectorToCore_apply_of_ne d L (Nat.zero_ne_add_one n)]
  | succ m =>
    change SymmetricFock.createSector m f ((sectorToCore d L n ψ).1 m) =
      (sectorToCore d L (n + 1) (SymmetricFock.createSector n f ψ)).1 (m + 1)
    by_cases hmn : m = n
    · subst hmn; simp
    · rw [sectorToCore_apply_of_ne d L hmn, map_zero,
        sectorToCore_apply_of_ne d L (Nat.succ_ne_succ_iff.mpr hmn)]

/-! ### 3. Site Creation, Annihilation, and Number Operators -/

/-- Bosonic annihilation operator $a_x$ at lattice site $x \in \Lambda$. -/
def aSite (d L : ℕ) [NeZero L] (x : LatticeSite d L) : Module.End ℂ (FockCore d L) :=
  annihilCore (siteBasisVec d L x)

theorem aSite_def (d L : ℕ) [NeZero L] (x : LatticeSite d L) :
    aSite d L x = annihilCore (siteBasisVec d L x) := by rfl

/-- Bosonic creation operator $a_x^\dagger$ at lattice site $x \in \Lambda$. -/
def aSiteDag (d L : ℕ) [NeZero L] (x : LatticeSite d L) : Module.End ℂ (FockCore d L) :=
  createCore (siteBasisVec d L x)

theorem aSiteDag_def (d L : ℕ) [NeZero L] (x : LatticeSite d L) :
    aSiteDag d L x = createCore (siteBasisVec d L x) := by rfl

/-- Site occupation-number operator $n_x := a_x^\dagger a_x$ at lattice site $x \in \Lambda$. -/
def numberSite (d L : ℕ) [NeZero L] (x : LatticeSite d L) : Module.End ℂ (FockCore d L) :=
  aSiteDag d L x * aSite d L x

theorem numberSite_def (d L : ℕ) [NeZero L] (x : LatticeSite d L) :
    numberSite d L x = aSiteDag d L x * aSite d L x := by rfl

/-- Total boson number operator $\sum_{x \in \Lambda} n_x$ on `FockCore d L`. -/
def totalNumberOp (d L : ℕ) [NeZero L] : Module.End ℂ (FockCore d L) :=
  ∑ x : LatticeSite d L, numberSite d L x

theorem totalNumberOp_def (d L : ℕ) [NeZero L] :
    totalNumberOp d L = ∑ x : LatticeSite d L, numberSite d L x := by rfl

/-- Site commutation relation $[a_x, a_y^\dagger] = \delta_{x, y}$. -/
theorem commutator_aSite_aSiteDag (d L : ℕ) [NeZero L] (x y : LatticeSite d L) :
    ⁅aSite d L x, aSiteDag d L y⁆ = if x = y then 1 else 0 := by
  rw [Ring.lie_def, aSite_def, aSiteDag_def, annihilCore_mul_createCore_sub, inner_siteBasisVec]
  split_ifs <;> simp

/-- Site annihilation operators commute: $[a_x, a_y] = 0$. -/
theorem commutator_aSite_aSite (d L : ℕ) [NeZero L] (x y : LatticeSite d L) :
    ⁅aSite d L x, aSite d L y⁆ = 0 := by
  rw [Ring.lie_def, aSite_def, aSite_def, annihilCore_mul_comm, sub_self]

/-- Site creation operators commute: $[a_x^\dagger, a_y^\dagger] = 0$. -/
theorem commutator_aSiteDag_aSiteDag (d L : ℕ) [NeZero L] (x y : LatticeSite d L) :
    ⁅aSiteDag d L x, aSiteDag d L y⁆ = 0 := by
  rw [Ring.lie_def, aSiteDag_def, aSiteDag_def, createCore_mul_comm, sub_self]

theorem inner_aSiteDag_left (d L : ℕ) [NeZero L] (x : LatticeSite d L) (Ψ Φ : FockCore d L) :
    ⟪aSiteDag d L x Ψ, Φ⟫_ℂ = ⟪Ψ, aSite d L x Φ⟫_ℂ :=
  inner_createCore_left (siteBasisVec d L x) Ψ Φ

theorem inner_aSite_left (d L : ℕ) [NeZero L] (x : LatticeSite d L) (Ψ Φ : FockCore d L) :
    ⟪aSite d L x Ψ, Φ⟫_ℂ = ⟪Ψ, aSiteDag d L x Φ⟫_ℂ :=
  inner_annihilCore_left (siteBasisVec d L x) Ψ Φ

end Papers.arxiv_2106_00863

end
