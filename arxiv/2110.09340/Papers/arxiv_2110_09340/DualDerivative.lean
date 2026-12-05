module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Van Tu Le, "Fixed points of Koch's maps",
   arXiv:2110.09340 (v1), https://arxiv.org/abs/2110.09340, DOI: https://doi.org/10.1090/ecgd/370.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_09340.Dynamics
public import PaperLib.LinearAlgebra.Eigenspace.Dual
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.StdBasis

/-!
# Post-Critically Finite Unicritical Orbits and the Dual Derivative of $F_{k,m}$

This module formalizes Sections 4.1, 4.2.1, and 4.2.2 of Van Tu Le,
*Fixed points of Koch's maps* (`arXiv:2110.09340v1`), under standard Lean axioms:

1. **Relation with post-critically finite unicritical polynomials** (Section 4.1, Remark 4.3,
   Proposition 4.4, Remark 4.5, and Lemma 4.6):
   preperiodic sequence types `IsSeqPreperiodicType` and exact types `IsSeqExactType`, monic
   centered unicritical polynomials $P(t) = t^d + c$ (`unicriticalPoly`) and their critical
   orbits $\boldsymbol{c}_P = (P^{\circ i}(0))_{i \ge 1}$ (`criticalOrbitSeq`), characterization
   of periodic critical orbits ($k = 0$), identification of fixed points $\mathbf{z} \in
   \mathcal{M}_{k,m}$ of $F_{k,m}$ with critical orbits of exact type $(k', m') \preceq (k, m)$,
   the converse root-of-unity realization for exact types (together with the $(1, 2)$
   counterexample for $P(t) = t^2 - 1$ showing exactness is required), and the post-critical
   locus criterion $\mathbf{z} \in \Delta_{k,m} \iff (k', m') \prec (k, m)$.
2. **Coordinate forms $\omega_i$, basis of $\mathcal{M}_{k,m}^*$, and transpose $L^*$**
   (Sections 4.2.1 and 4.2.2, Lemmas 4.7 and 4.8):
   dual coordinate functionals `omegaForm` and `omegaFormNat`, the basis
   $\{\omega_1, \dots, \omega_{k+m-1}\}$ (`omegaBasis`) of $\mathcal{M}_{k,m}^*$, derivative
   weights $\delta_i = d z_i^{d-1}$ (`deltaCoeff`), the linearized derivative
   $L = D_{\mathbf{z}} F_{k,m}$ (`moduliDerivLinear`) with subspace restriction compatibility,
   and the explicit action of the transpose $L^*$ on $\omega_1$ and $\omega_i$ ($i \ge 2$).
-/

public section

namespace Papers.arxiv_2110_09340

open Polynomial Set Function

/-! ### Section 4.1: Preperiodic sequence types and post-critically finite unicritical orbits -/

section PostcriticallyFiniteOrbits

/-- A sequence $x \in \mathcal{E} = \mathbb{C}^{\mathbb{N}^*}$ is preperiodic of type $(k, m)$
if $x \in \mathcal{P}_{k,m}$, i.e., $x_{i+m} = x_i$ for all $i \ge k + 1$. -/
def IsSeqPreperiodicType (x : ℕ+ → ℂ) (k : ℕ) (m : ℕ+) : Prop :=
  x ∈ preperSubspace k m

lemma isSeqPreperiodicType_def (x : ℕ+ → ℂ) (k : ℕ) (m : ℕ+) :
    IsSeqPreperiodicType x k m = (x ∈ preperSubspace k m) := by rfl

@[simp] lemma isSeqPreperiodicType_iff {x : ℕ+ → ℂ} {k : ℕ} {m : ℕ+} :
    IsSeqPreperiodicType x k m ↔ x ∈ preperSubspace k m := by rfl

lemma isSeqPreperiodicType_iff_forall {x : ℕ+ → ℂ} {k : ℕ} {m : ℕ+} :
    IsSeqPreperiodicType x k m ↔ ∀ i : ℕ+, k + 1 ≤ (i : ℕ) → x (i + m) = x i := by
  rw [isSeqPreperiodicType_iff, mem_preperSubspace_iff]

lemma IsSeqPreperiodicType.mono {x : ℕ+ → ℂ} {k k' : ℕ} {m m' : ℕ+}
    (h : IsSeqPreperiodicType x k m) (hk : k ≤ k') (hm : (m : ℕ) ∣ (m' : ℕ)) :
    IsSeqPreperiodicType x k' m' := by
  rw [isSeqPreperiodicType_iff] at h
  rw [isSeqPreperiodicType_iff_forall]
  rcases hm with ⟨t, ht⟩
  intro i hi
  have h1 := seqAtZero_add_mul_of_mem_preperSubspace h
    (n := (i : ℕ)) (by omega) t
  have hstep : (i : ℕ) + t * (m : ℕ) = ((i + m' : ℕ+) : ℕ) := by
    rw [PNat.add_coe, ht, mul_comm]
  rwa [hstep, seqAtZero_pnat, seqAtZero_pnat] at h1

lemma IsSeqPreperiodicType.of_le_left {x : ℕ+ → ℂ} {k k' : ℕ} {m m' : ℕ+}
    (h : IsSeqPreperiodicType x k m) (h' : IsSeqPreperiodicType x k' m') (hkk' : k ≤ k') :
    IsSeqPreperiodicType x k m' := by
  rw [isSeqPreperiodicType_iff] at h
  rw [isSeqPreperiodicType_iff_forall] at h' ⊢
  intro i hi
  let t := k' - k
  have hle : k' - k ≤ t * (m : ℕ) := Nat.le_mul_of_pos_right _ m.pos
  let j : ℕ+ := ⟨(i : ℕ) + t * (m : ℕ), Nat.add_pos_left i.pos _⟩
  have hj_val : (j : ℕ) = (i : ℕ) + t * (m : ℕ) := rfl
  have hxi : x j = x i := by
    have h1 := seqAtZero_add_mul_of_mem_preperSubspace h (n := (i : ℕ)) hi t
    rwa [← hj_val, seqAtZero_pnat, seqAtZero_pnat] at h1
  have hxim : x (j + m') = x (i + m') := by
    have h1 := seqAtZero_add_mul_of_mem_preperSubspace h
      (n := ((i + m' : ℕ+) : ℕ)) (by rw [PNat.add_coe]; omega) t
    have hjm : ((j + m' : ℕ+) : ℕ) = ((i + m' : ℕ+) : ℕ) + t * (m : ℕ) := by
      rw [PNat.add_coe, PNat.add_coe, hj_val]; ring
    rwa [← hjm, seqAtZero_pnat, seqAtZero_pnat] at h1
  rw [← hxim, h' j (by rw [hj_val]; omega), hxi]

/-- A sequence $x \in \mathcal{E}$ is preperiodic of exact type $(k, m)$ if $x \in
\mathcal{P}_{k,m}$ and $k$ and $m$ are the smallest preperiod and period satisfying this
condition. -/
def IsSeqExactType (x : ℕ+ → ℂ) (k : ℕ) (m : ℕ+) : Prop :=
  IsSeqPreperiodicType x k m ∧
    (∀ k' : ℕ, ∀ m' : ℕ+, IsSeqPreperiodicType x k' m' → k ≤ k') ∧
    (∀ m' : ℕ+, IsSeqPreperiodicType x k m' → (m : ℕ) ≤ (m' : ℕ))

lemma isSeqExactType_def (x : ℕ+ → ℂ) (k : ℕ) (m : ℕ+) :
    IsSeqExactType x k m =
      (IsSeqPreperiodicType x k m ∧
        (∀ k' : ℕ, ∀ m' : ℕ+, IsSeqPreperiodicType x k' m' → k ≤ k') ∧
        (∀ m' : ℕ+, IsSeqPreperiodicType x k m' → (m : ℕ) ≤ (m' : ℕ))) := by rfl

lemma isSeqExactType_iff {x : ℕ+ → ℂ} {k : ℕ} {m : ℕ+} :
    IsSeqExactType x k m ↔
      IsSeqPreperiodicType x k m ∧
        (∀ k' : ℕ, ∀ m' : ℕ+, IsSeqPreperiodicType x k' m' → k ≤ k') ∧
        (∀ m' : ℕ+, IsSeqPreperiodicType x k m' → (m : ℕ) ≤ (m' : ℕ)) := by rfl

lemma IsSeqExactType.isSeqPreperiodicType {x : ℕ+ → ℂ} {k : ℕ} {m : ℕ+}
    (h : IsSeqExactType x k m) : IsSeqPreperiodicType x k m := h.1

lemma IsSeqExactType.mem_preperSubspace {x : ℕ+ → ℂ} {k : ℕ} {m : ℕ+}
    (h : IsSeqExactType x k m) : x ∈ preperSubspace k m :=
  isSeqPreperiodicType_iff.mp h.1

lemma IsSeqExactType.le_of_isSeqPreperiodicType {x : ℕ+ → ℂ} {k k' : ℕ} {m m' : ℕ+}
    (h : IsSeqExactType x k m) (h' : IsSeqPreperiodicType x k' m') : k ≤ k' :=
  h.2.1 k' m' h'

lemma IsSeqExactType.period_le_of_isSeqPreperiodicType {x : ℕ+ → ℂ} {k : ℕ} {m m' : ℕ+}
    (h : IsSeqExactType x k m) (h' : IsSeqPreperiodicType x k m') : (m : ℕ) ≤ (m' : ℕ) :=
  h.2.2 m' h'

lemma IsSeqExactType.dvd_of_isSeqPreperiodicType {x : ℕ+ → ℂ} {k k' : ℕ} {m m' : ℕ+}
    (hex : IsSeqExactType x k m) (h' : IsSeqPreperiodicType x k' m') :
    (m : ℕ) ∣ (m' : ℕ) := by
  have hm' : IsSeqPreperiodicType x k m' :=
    hex.1.of_le_left h' (hex.le_of_isSeqPreperiodicType h')
  by_contra hndvd
  have hmod_pos : 0 < (m' : ℕ) % (m : ℕ) :=
    Nat.pos_of_ne_zero fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
  let r : ℕ+ := ⟨(m' : ℕ) % (m : ℕ), hmod_pos⟩
  have hr_lt : (r : ℕ) < (m : ℕ) := Nat.mod_lt (m' : ℕ) m.pos
  have hr_pre : IsSeqPreperiodicType x k r := by
    rw [isSeqPreperiodicType_iff_forall]
    intro i hi
    have hmul := seqAtZero_add_mul_of_mem_preperSubspace hex.mem_preperSubspace
      (n := ((i + r : ℕ+) : ℕ)) (by rw [PNat.add_coe]; omega) ((m' : ℕ) / (m : ℕ))
    have hdecomp : ((i + r : ℕ+) : ℕ) + ((m' : ℕ) / (m : ℕ)) * (m : ℕ) =
        ((i + m' : ℕ+) : ℕ) := by
      rw [PNat.add_coe, PNat.add_coe]
      change (i : ℕ) + (m' : ℕ) % (m : ℕ) + ((m' : ℕ) / (m : ℕ)) * (m : ℕ) =
        (i : ℕ) + (m' : ℕ)
      have hdiv := Nat.div_add_mod (m' : ℕ) (m : ℕ)
      have hcomm := Nat.mul_comm (m : ℕ) ((m' : ℕ) / (m : ℕ))
      omega
    rw [hdecomp, seqAtZero_pnat, seqAtZero_pnat] at hmul
    exact hmul.symm.trans ((isSeqPreperiodicType_iff_forall.mp hm') i hi)
  exact absurd (hex.period_le_of_isSeqPreperiodicType hr_pre) (not_le_of_gt hr_lt)

lemma IsSeqExactType.unique {x : ℕ+ → ℂ} {k₁ k₂ : ℕ} {m₁ m₂ : ℕ+}
    (h₁ : IsSeqExactType x k₁ m₁) (h₂ : IsSeqExactType x k₂ m₂) :
    k₁ = k₂ ∧ m₁ = m₂ := by
  have hk : k₁ = k₂ :=
    le_antisymm (h₁.le_of_isSeqPreperiodicType h₂.1) (h₂.le_of_isSeqPreperiodicType h₁.1)
  subst hk
  refine ⟨rfl, Subtype.ext ?_⟩
  exact le_antisymm (h₁.period_le_of_isSeqPreperiodicType h₂.1)
    (h₂.period_le_of_isSeqPreperiodicType h₁.1)

theorem existsUnique_seqExactType_of_mem_preperSubspace {x : ℕ+ → ℂ} {k : ℕ} {m : ℕ+}
    (hx : x ∈ preperSubspace k m) :
    ∃! p : ℕ × ℕ+, IsSeqExactType x p.1 p.2 := by
  classical
  have hex_k : ∃ k' : ℕ, ∃ m' : ℕ+, IsSeqPreperiodicType x k' m' := ⟨k, m, hx⟩
  let k₀ := Nat.find hex_k
  have hk₀_ex : ∃ m' : ℕ, ∃ hm' : 0 < m', IsSeqPreperiodicType x k₀ ⟨m', hm'⟩ := by
    rcases Nat.find_spec hex_k with ⟨m', hm'⟩
    exact ⟨(m' : ℕ), m'.pos, hm'⟩
  let m₀_nat := Nat.find hk₀_ex
  rcases Nat.find_spec hk₀_ex with ⟨hm₀_pos, hm₀_pre⟩
  let m₀ : ℕ+ := ⟨m₀_nat, hm₀_pos⟩
  have hex₀ : IsSeqExactType x k₀ m₀ :=
    ⟨hm₀_pre, fun k' m' h' ↦ Nat.find_min' hex_k ⟨m', h'⟩,
      fun m' h' ↦ Nat.find_min' hk₀_ex ⟨m'.pos, h'⟩⟩
  refine ⟨(k₀, m₀), hex₀, fun ⟨k₁, m₁⟩ h₁ ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ := h₁.unique hex₀
  rfl

lemma IsSeqExactType.seqAtZero_add_period_ne {x : ℕ+ → ℂ} {k : ℕ} {m : ℕ+}
    (hex : IsSeqExactType x k m) (hk : 1 ≤ k) :
    seqAtZero x (k + (m : ℕ)) ≠ seqAtZero x k := by
  intro heq
  have hpre : IsSeqPreperiodicType x (k - 1) m := by
    rw [isSeqPreperiodicType_iff_forall]
    intro i hi
    by_cases hik : (i : ℕ) = k
    · have him : ((i + m : ℕ+) : ℕ) = k + (m : ℕ) := by rw [PNat.add_coe, hik]
      rw [← seqAtZero_pnat x (i + m), ← seqAtZero_pnat x i, him, hik, heq]
    · exact (isSeqPreperiodicType_iff_forall.mp hex.1) i (by omega)
  exact absurd (hex.le_of_isSeqPreperiodicType hpre) (by omega)

/-- Monic centered unicritical polynomial $P(t) = t^d + c \in \mathbb{C}[t]$. -/
noncomputable def unicriticalPoly (d : ℕ) (c : ℂ) : ℂ[X] :=
  Polynomial.X ^ d + Polynomial.C c

lemma unicriticalPoly_def (d : ℕ) (c : ℂ) :
    unicriticalPoly d c = Polynomial.X ^ d + Polynomial.C c := by rfl

@[simp] lemma eval_unicriticalPoly (d : ℕ) (c z : ℂ) :
    (unicriticalPoly d c).eval z = z ^ d + c := by
  simp [unicriticalPoly]

@[simp] lemma eval_derivative_unicriticalPoly (d : ℕ) (c z : ℂ) :
    (unicriticalPoly d c).derivative.eval z = (d : ℂ) * z ^ (d - 1) := by
  simp [unicriticalPoly, Polynomial.derivative_X_pow]

@[simp] lemma natDegree_unicriticalPoly (d : ℕ) (c : ℂ) :
    (unicriticalPoly d c).natDegree = d := by
  rw [unicriticalPoly_def, Polynomial.natDegree_add_C, Polynomial.natDegree_X_pow]

@[simp] theorem criticalPoints_unicriticalPoly {d : ℕ} (hd : 2 ≤ d) (c : ℂ) :
    (unicriticalPoly d c).criticalPoints = {0} := by
  ext z
  rw [Polynomial.mem_criticalPoints, eval_derivative_unicriticalPoly, Set.mem_singleton_iff,
    mul_eq_zero]
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [hd0, pow_eq_zero_iff (by omega : d - 1 ≠ 0)]

/-- Critical orbit sequence $\boldsymbol{c}_P = (P^{\circ i}(0))_{i \ge 1} \in \mathcal{E}$
of a polynomial $P \in \mathbb{C}[X]$. -/
noncomputable def criticalOrbitSeq (P : ℂ[X]) : ℕ+ → ℂ :=
  fun i ↦ (P.eval^[(i : ℕ)]) 0

lemma criticalOrbitSeq_def (P : ℂ[X]) :
    criticalOrbitSeq P = fun i : ℕ+ ↦ (P.eval^[(i : ℕ)]) 0 := by rfl

@[simp] lemma criticalOrbitSeq_apply (P : ℂ[X]) (i : ℕ+) :
    criticalOrbitSeq P i = (P.eval^[(i : ℕ)]) 0 := by rfl

@[simp] lemma seqAtZero_criticalOrbitSeq (P : ℂ[X]) (n : ℕ) :
    seqAtZero (criticalOrbitSeq P) n = (P.eval^[n]) 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · let np : ℕ+ := ⟨n, Nat.pos_of_ne_zero hn⟩
    rw [show n = (np : ℕ) from rfl, seqAtZero_pnat, criticalOrbitSeq_apply]

lemma criticalOrbitSeq_one (P : ℂ[X]) :
    criticalOrbitSeq P 1 = P.eval 0 := by rfl

lemma criticalOrbitSeq_unicriticalPoly_one {d : ℕ} (hd : 1 ≤ d) (c : ℂ) :
    criticalOrbitSeq (unicriticalPoly d c) 1 = c := by
  rw [criticalOrbitSeq_one, eval_unicriticalPoly, zero_pow (by omega : d ≠ 0), zero_add]

lemma seqAtZero_criticalOrbitSeq_succ (P : ℂ[X]) (n : ℕ) :
    seqAtZero (criticalOrbitSeq P) (n + 1) =
      P.eval (seqAtZero (criticalOrbitSeq P) n) := by
  rw [seqAtZero_criticalOrbitSeq, seqAtZero_criticalOrbitSeq, iterate_succ_apply']

lemma criticalOrbitSeq_succ (P : ℂ[X]) (n : ℕ) :
    criticalOrbitSeq P ⟨n + 1, Nat.succ_pos n⟩ =
      P.eval (seqAtZero (criticalOrbitSeq P) n) := by
  change (P.eval^[n + 1]) 0 = P.eval (seqAtZero (criticalOrbitSeq P) n)
  rw [seqAtZero_criticalOrbitSeq, iterate_succ_apply']

lemma criticalOrbitSeq_mem_preperSubspace_iff (P : ℂ[X]) (k : ℕ) (m : ℕ+) :
    criticalOrbitSeq P ∈ preperSubspace k m ↔
      (P.eval^[k + 1 + (m : ℕ)]) 0 = (P.eval^[k + 1]) 0 := by
  rw [mem_preperSubspace_iff]
  constructor
  · intro h
    let ik1 : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
    have h1 := h ik1 le_rfl
    rwa [criticalOrbitSeq_apply, criticalOrbitSeq_apply, PNat.add_coe] at h1
  · intro h i hi
    rw [criticalOrbitSeq_apply, criticalOrbitSeq_apply, PNat.add_coe]
    let r := (i : ℕ) - (k + 1)
    have h1 : (i : ℕ) + (m : ℕ) = r + (k + 1 + (m : ℕ)) := by omega
    have h2 : (i : ℕ) = r + (k + 1) := by omega
    rw [h1, h2, Function.iterate_add_apply _ r (k + 1 + (m : ℕ)),
      Function.iterate_add_apply _ r (k + 1), h]

lemma criticalOrbitSeq_isSeqPreperiodicType_of_eq (P : ℂ[X]) {i j : ℕ+}
    (hij : (i : ℕ) < (j : ℕ)) (heq : criticalOrbitSeq P i = criticalOrbitSeq P j) :
    IsSeqPreperiodicType (criticalOrbitSeq P) ((i : ℕ) - 1) ⟨(j : ℕ) - (i : ℕ), by omega⟩ := by
  let dij : ℕ+ := ⟨(j : ℕ) - (i : ℕ), by omega⟩
  change IsSeqPreperiodicType (criticalOrbitSeq P) ((i : ℕ) - 1) dij
  rw [isSeqPreperiodicType_iff, criticalOrbitSeq_mem_preperSubspace_iff]
  have h1 : (i : ℕ) - 1 + 1 + (dij : ℕ) = (j : ℕ) := by
    change (i : ℕ) - 1 + 1 + ((j : ℕ) - (i : ℕ)) = (j : ℕ)
    have := i.pos; omega
  have h2 : (i : ℕ) - 1 + 1 = (i : ℕ) := by have := i.pos; omega
  rw [h1, h2]
  exact heq.symm

/-- A monic centered unicritical polynomial $P(t) = t^d + c$ has type $(k, m)$ if $d \ge 2$ and
its critical orbit $\boldsymbol{c}_P$ has type $(k, m)$. -/
def IsUnicriticalOfType (d : ℕ) (c : ℂ) (k : ℕ) (m : ℕ+) : Prop :=
  2 ≤ d ∧ IsSeqPreperiodicType (criticalOrbitSeq (unicriticalPoly d c)) k m

lemma isUnicriticalOfType_def (d : ℕ) (c : ℂ) (k : ℕ) (m : ℕ+) :
    IsUnicriticalOfType d c k m =
      (2 ≤ d ∧ IsSeqPreperiodicType (criticalOrbitSeq (unicriticalPoly d c)) k m) := by rfl

@[simp] lemma isUnicriticalOfType_iff {d : ℕ} {c : ℂ} {k : ℕ} {m : ℕ+} :
    IsUnicriticalOfType d c k m ↔
      2 ≤ d ∧ IsSeqPreperiodicType (criticalOrbitSeq (unicriticalPoly d c)) k m := by rfl

lemma IsUnicriticalOfType.two_le {d : ℕ} {c : ℂ} {k : ℕ} {m : ℕ+}
    (h : IsUnicriticalOfType d c k m) : 2 ≤ d := h.1

lemma IsUnicriticalOfType.isSeqPreperiodicType {d : ℕ} {c : ℂ} {k : ℕ} {m : ℕ+}
    (h : IsUnicriticalOfType d c k m) :
    IsSeqPreperiodicType (criticalOrbitSeq (unicriticalPoly d c)) k m := h.2

/-- A monic centered unicritical polynomial $P(t) = t^d + c$ has exact type $(k, m)$ if $d \ge 2$
and its critical orbit $\boldsymbol{c}_P$ has exact type $(k, m)$. -/
def IsUnicriticalOfExactType (d : ℕ) (c : ℂ) (k : ℕ) (m : ℕ+) : Prop :=
  2 ≤ d ∧ IsSeqExactType (criticalOrbitSeq (unicriticalPoly d c)) k m

lemma isUnicriticalOfExactType_def (d : ℕ) (c : ℂ) (k : ℕ) (m : ℕ+) :
    IsUnicriticalOfExactType d c k m =
      (2 ≤ d ∧ IsSeqExactType (criticalOrbitSeq (unicriticalPoly d c)) k m) := by rfl

@[simp] lemma isUnicriticalOfExactType_iff {d : ℕ} {c : ℂ} {k : ℕ} {m : ℕ+} :
    IsUnicriticalOfExactType d c k m ↔
      2 ≤ d ∧ IsSeqExactType (criticalOrbitSeq (unicriticalPoly d c)) k m := by rfl

lemma IsUnicriticalOfExactType.two_le {d : ℕ} {c : ℂ} {k : ℕ} {m : ℕ+}
    (h : IsUnicriticalOfExactType d c k m) : 2 ≤ d := h.1

lemma IsUnicriticalOfExactType.isSeqExactType {d : ℕ} {c : ℂ} {k : ℕ} {m : ℕ+}
    (h : IsUnicriticalOfExactType d c k m) :
    IsSeqExactType (criticalOrbitSeq (unicriticalPoly d c)) k m := h.2

lemma IsUnicriticalOfExactType.isUnicriticalOfType {d : ℕ} {c : ℂ} {k : ℕ} {m : ℕ+}
    (h : IsUnicriticalOfExactType d c k m) : IsUnicriticalOfType d c k m :=
  ⟨h.1, h.2.1⟩

/-- Every unicritical polynomial $P(t) = t^d + c$ ($d \ge 2$) of type $(k, m)$ is
post-critically finite. -/
theorem isPostcriticallyFinite_unicriticalPoly_of_mem_preperSubspace {d : ℕ} (hd : 2 ≤ d)
    {c : ℂ} {k : ℕ} {m : ℕ+}
    (hmem : criticalOrbitSeq (unicriticalPoly d c) ∈ preperSubspace k m) :
    (unicriticalPoly d c).IsPostcriticallyFinite := by
  let orb := criticalOrbitSeq (unicriticalPoly d c)
  let trunc : Fin (k + (m : ℕ)) → ℂ := preperCoordEquiv k m ⟨orb, hmem⟩
  rw [Polynomial.isPostcriticallyFinite_iff]
  refine (Set.finite_range trunc).subset fun z hz ↦ ?_
  rw [Polynomial.mem_postCriticalSet, criticalPoints_unicriticalPoly hd] at hz
  rcases hz with ⟨n, hn, z₀, hz₀, rfl⟩
  rw [Set.mem_singleton_iff.mp hz₀]
  let idx : ℕ+ := ⟨n, by omega⟩
  have hval : ((unicriticalPoly d c).eval^[n]) 0 = orb idx := rfl
  rw [hval]
  let r₀ : Fin (k + (m : ℕ)) :=
    ⟨if n ≤ k then n - 1 else k + (n - (k + 1)) % (m : ℕ), by
      split_ifs with h
      · omega
      · have := Nat.mod_lt (n - (k + 1)) m.pos; omega⟩
  refine ⟨r₀, ?_⟩
  dsimp only [trunc, r₀]
  rw [preperCoordEquiv_apply]
  by_cases hnk : n ≤ k
  · simp only [hnk, ↓reduceIte]
    exact congrArg orb (Subtype.ext (show n - 1 + 1 = n by omega))
  · simp only [hnk, ↓reduceIte]
    have hdecomp : n = (k + 1 + (n - (k + 1)) % (m : ℕ)) +
        ((n - (k + 1)) / (m : ℕ)) * (m : ℕ) := by
      have hdiv := Nat.div_add_mod (n - (k + 1)) (m : ℕ)
      have hcomm := Nat.mul_comm (m : ℕ) ((n - (k + 1)) / (m : ℕ))
      omega
    have hper := seqAtZero_add_mul_of_mem_preperSubspace hmem
      (n := k + 1 + (n - (k + 1)) % (m : ℕ)) (by omega) ((n - (k + 1)) / (m : ℕ))
    rw [← hdecomp, seqAtZero_of_pos _ (by omega), seqAtZero_of_pos _ (by omega)] at hper
    refine (congrArg orb (Subtype.ext ?_)).trans hper.symm
    change k + (n - (k + 1)) % (m : ℕ) + 1 = k + 1 + (n - (k + 1)) % (m : ℕ)
    omega

theorem IsUnicriticalOfType.isPostcriticallyFinite {d : ℕ} {c : ℂ} {k : ℕ} {m : ℕ+}
    (h : IsUnicriticalOfType d c k m) : (unicriticalPoly d c).IsPostcriticallyFinite :=
  isPostcriticallyFinite_unicriticalPoly_of_mem_preperSubspace h.1
    (isSeqPreperiodicType_iff.mp h.2)

theorem IsUnicriticalOfExactType.isPostcriticallyFinite {d : ℕ} {c : ℂ} {k : ℕ} {m : ℕ+}
    (h : IsUnicriticalOfExactType d c k m) : (unicriticalPoly d c).IsPostcriticallyFinite :=
  h.isUnicriticalOfType.isPostcriticallyFinite

/-- A unicritical polynomial $P(t) = t^d + c$ ($d \ge 1$) has critical orbit in
$\mathcal{P}_{0,m}$ if and only if its critical point $0$ satisfies $P^{\circ m}(0) = 0$. -/
theorem criticalOrbitSeq_unicriticalPoly_mem_preperSubspace_zero_iff {d : ℕ} (hd : 1 ≤ d)
    (c : ℂ) (m : ℕ+) :
    criticalOrbitSeq (unicriticalPoly d c) ∈ preperSubspace 0 m ↔
      ((unicriticalPoly d c).eval^[(m : ℕ)]) 0 = 0 := by
  rw [criticalOrbitSeq_mem_preperSubspace_iff, zero_add, add_comm 1 (m : ℕ),
    iterate_succ_apply', iterate_one, eval_unicriticalPoly, eval_unicriticalPoly,
    zero_pow (by omega : d ≠ 0), zero_add, add_eq_right, pow_eq_zero_iff (by omega : d ≠ 0)]

theorem isUnicriticalOfType_zero_iff {d : ℕ} (hd : 2 ≤ d) (c : ℂ) (m : ℕ+) :
    IsUnicriticalOfType d c 0 m ↔ IsPeriodicPt (unicriticalPoly d c).eval (m : ℕ) 0 := by
  rw [isUnicriticalOfType_iff, isSeqPreperiodicType_iff,
    criticalOrbitSeq_unicriticalPoly_mem_preperSubspace_zero_iff (by omega)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hd, h⟩⟩

/-- Every fixed point of the global sequence map $F_{k,m}$ on $\mathcal{E}$ belongs to
$\mathcal{M}_{k,m}$. -/
theorem fixedPt_kochSeqMap_mem_moduliSubspace {d : ℕ} (hd : 2 ≤ d) {β : ℂ} (hβd : β ^ d = 1)
    (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+) {z : ℕ+ → ℂ} (hz : IsFixedPt (kochSeqMap d β k m) z) :
    z ∈ moduliSubspace β k m := by
  have hmem : z ∈ ⋂ n ≥ 1, Set.range ((kochSeqMap d β k m)^[n]) :=
    Set.mem_iInter₂.mpr fun n _ ↦ ⟨z, hz.iterate n⟩
  rwa [iInter_range_iterate_kochSeqMap hd hβd hβ1 k m] at hmem

/-- Every fixed point $\mathbf{z} \in \mathcal{M}_{k,m}$ of $F_{k,m}$ coincides with the
critical orbit $\boldsymbol{c}_P$ of $P(t) = t^d + z_1$. -/
theorem fixedPt_moduliMap_eq_criticalOrbitSeq {d : ℕ} {β : ℂ} {hd : 2 ≤ d}
    {hβd : β ^ d = 1} {hβ1 : β ≠ 1} {k : ℕ} {m : ℕ+} {z : ↥(moduliSubspace β k m)}
    (hz : IsFixedPt (moduliMap d β hd hβd hβ1 k m) z) :
    (z : ℕ+ → ℂ) = criticalOrbitSeq (unicriticalPoly d ((z : ℕ+ → ℂ) 1)) := by
  have hz_seq : kochSeqMap d β k m z = (z : ℕ+ → ℂ) := by
    rw [← coe_moduliMap_apply d β hd hβd hβ1 k m z, hz.eq]
  suffices hall : ∀ (n : ℕ) (hn : 0 < n),
      (z : ℕ+ → ℂ) ⟨n, hn⟩ =
        ((unicriticalPoly d ((z : ℕ+ → ℂ) 1)).eval^[n]) 0 by
    ext ⟨n, hn⟩; exact hall n hn
  intro n
  induction n with
  | zero => intro hn; omega
  | succ n ih =>
    intro _
    rcases eq_or_ne n 0 with rfl | hn0
    · change (z : ℕ+ → ℂ) 1 = (unicriticalPoly d ((z : ℕ+ → ℂ) 1)).eval 0
      simp [zero_pow (by omega : d ≠ 0)]
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      let np1 : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
      have hstep := kochSeqMap_apply_of_two_le d β k m z (i := np1)
        (by change 2 ≤ n + 1; omega)
      rw [hz_seq, show (np1 : ℕ) - 1 = n from rfl, seqAtZero_of_pos _ hn_pos,
        ih hn_pos] at hstep
      rw [iterate_succ_apply', eval_unicriticalPoly]
      exact hstep

theorem fixedPt_moduliMap_isUnicriticalOfType {d : ℕ} {β : ℂ} {hd : 2 ≤ d}
    {hβd : β ^ d = 1} {hβ1 : β ≠ 1} {k : ℕ} {m : ℕ+} {z : ↥(moduliSubspace β k m)}
    (hz : IsFixedPt (moduliMap d β hd hβd hβ1 k m) z) :
    IsUnicriticalOfType d ((z : ℕ+ → ℂ) 1) k m := by
  rw [isUnicriticalOfType_iff, isSeqPreperiodicType_iff,
    ← fixedPt_moduliMap_eq_criticalOrbitSeq hz]
  exact ⟨hd, (mem_moduliSubspace_iff.mp z.2).1⟩

/-- If $\mathbf{z} \in \mathcal{M}_{k,m}$ is a fixed point of $F_{k,m}$ and $(k', m')$ is the
exact type of $\mathbf{z}$, then $P(t) = t^d + z_1$ has exact type $(k', m')$ and
$(k', m') \preceq (k, m)$. -/
theorem fixedPt_moduliMap_isUnicriticalOfExactType_and_kochPairLE
    {d : ℕ} {β : ℂ} {hd : 2 ≤ d} {hβd : β ^ d = 1} {hβ1 : β ≠ 1}
    {k k' : ℕ} {m m' : ℕ+} {z : ↥(moduliSubspace β k m)}
    (hz : IsFixedPt (moduliMap d β hd hβd hβ1 k m) z)
    (hex : IsSeqExactType (z : ℕ+ → ℂ) k' m') :
    IsUnicriticalOfExactType d ((z : ℕ+ → ℂ) 1) k' m' ∧ KochPairLE (k', m') (k, m) := by
  have horb := fixedPt_moduliMap_eq_criticalOrbitSeq hz
  refine ⟨⟨hd, horb ▸ hex⟩, ?_⟩
  rcases mem_moduliSubspace_iff.mp z.2 with ⟨hzP, hzH⟩
  have hk_le : k' ≤ k := hex.le_of_isSeqPreperiodicType hzP
  have hm_dvd : (m' : ℕ) ∣ (m : ℕ) := hex.dvd_of_isSeqPreperiodicType hzP
  rw [kochPairLE_iff]
  refine ⟨hm_dvd, ?_⟩
  by_cases hkeq : k' = k
  · exact Or.inl hkeq
  · right
    have hk_gt : k' + 1 ≤ k := by omega
    rcases hm_dvd with ⟨t, ht⟩
    have hz_eq : seqAtZero (z : ℕ+ → ℂ) (k + (m : ℕ)) = seqAtZero (z : ℕ+ → ℂ) k := by
      rw [ht, mul_comm (m' : ℕ) t]
      exact seqAtZero_add_mul_of_mem_preperSubspace hex.mem_preperSubspace hk_gt t
    have hrel := mem_hyperSubspace_iff.mp hzH
    rw [hz_eq] at hrel
    have hzk0 : seqAtZero (z : ℕ+ → ℂ) k = 0 := by
      have hmul : (β - 1) * seqAtZero (z : ℕ+ → ℂ) k = 0 := by linear_combination hrel
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hβ1)
    let kp : ℕ+ := ⟨k, by omega⟩
    have hiter0 : ((unicriticalPoly d ((z : ℕ+ → ℂ) 1)).eval^[(kp : ℕ)]) 0 = 0 := by
      rw [← seqAtZero_criticalOrbitSeq, ← horb]
      exact hzk0
    have hpre0 : IsSeqPreperiodicType (z : ℕ+ → ℂ) 0 kp := by
      rw [isSeqPreperiodicType_iff, horb,
        criticalOrbitSeq_unicriticalPoly_mem_preperSubspace_zero_iff (by omega)]
      exact hiter0
    have hk'0 : k' = 0 := Nat.eq_zero_of_le_zero (hex.le_of_isSeqPreperiodicType hpre0)
    exact ⟨hk'0, hex.dvd_of_isSeqPreperiodicType hpre0⟩

theorem existsUnique_fixedPt_moduliMap_exactType
    {d : ℕ} {β : ℂ} {hd : 2 ≤ d} {hβd : β ^ d = 1} {hβ1 : β ≠ 1}
    {k : ℕ} {m : ℕ+} {z : ↥(moduliSubspace β k m)}
    (hz : IsFixedPt (moduliMap d β hd hβd hβ1 k m) z) :
    ∃! p : ℕ × ℕ+,
      IsSeqExactType (z : ℕ+ → ℂ) p.1 p.2 ∧
        IsUnicriticalOfExactType d ((z : ℕ+ → ℂ) 1) p.1 p.2 ∧
        KochPairLE p (k, m) := by
  obtain ⟨⟨k', m'⟩, hex, huniq⟩ :=
    existsUnique_seqExactType_of_mem_preperSubspace (mem_moduliSubspace_iff.mp z.2).1
  refine ⟨(k', m'), ⟨hex, fixedPt_moduliMap_isUnicriticalOfExactType_and_kochPairLE hz hex⟩,
    fun ⟨k₁, m₁⟩ h₁ ↦ huniq (k₁, m₁) h₁.1⟩

private lemma exists_rootOfUnity_ne_one {d : ℕ} (hd : 2 ≤ d) :
    ∃ β : ℂ, β ^ d = 1 ∧ β ≠ 1 := by
  have hgeom : ∀ n : ℕ,
      (Polynomial.X - 1 : ℂ[X]) * (∑ j ∈ Finset.range n, Polynomial.X ^ j) =
        Polynomial.X ^ n - 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  let q : ℂ[X] := ∑ j ∈ Finset.range d, Polynomial.X ^ j
  have hmul : (Polynomial.X - 1) * q = Polynomial.X ^ d - 1 := hgeom d
  have hdeg_ne : q.degree ≠ 0 := by
    intro hdeg0
    rw [Polynomial.degree_eq_natDegree (fun h0 ↦ by
      rw [h0, mul_zero] at hmul
      have := congrArg (fun p : ℂ[X] ↦ p.eval 0) hmul
      simp [zero_pow (by omega : d ≠ 0)] at this)] at hdeg0
    have hnat0 : q.natDegree = 0 := WithBot.coe_eq_coe.mp hdeg0
    rw [Polynomial.eq_C_of_natDegree_eq_zero hnat0] at hmul
    have h1 := congrArg Polynomial.natDegree hmul
    have hd_deg : (Polynomial.X ^ d - (1 : ℂ[X])).natDegree = d := by
      rw [show (1 : ℂ[X]) = Polynomial.C 1 from rfl, Polynomial.natDegree_sub_C,
        Polynomial.natDegree_X_pow]
    have hle : ((Polynomial.X - 1) * Polynomial.C (q.coeff 0)).natDegree ≤ 1 := by
      refine Polynomial.natDegree_mul_le.trans ?_
      have hX1 : (Polynomial.X - (1 : ℂ[X])).natDegree ≤ 1 := by
        rw [show (1 : ℂ[X]) = Polynomial.C 1 from rfl, Polynomial.natDegree_sub_C]
        exact Polynomial.natDegree_X_le
      rw [Polynomial.natDegree_C, add_zero]
      exact hX1
    omega
  obtain ⟨β, hβroot⟩ := IsAlgClosed.exists_root q hdeg_ne
  rw [Polynomial.IsRoot.def] at hβroot
  have hβd_sub : (β - 1) * q.eval β = β ^ d - 1 := by
    have hval := congrArg (fun p : ℂ[X] ↦ p.eval β) hmul
    simpa [Polynomial.eval_mul, Polynomial.eval_sub] using hval
  rw [hβroot, mul_zero] at hβd_sub
  refine ⟨β, sub_eq_zero.mp hβd_sub.symm, ?_⟩
  rintro rfl
  have hev1 : q.eval 1 = (d : ℂ) := by simp [q]
  exact Nat.cast_ne_zero.mpr (by omega) (hev1.symm.trans hβroot)

/-- For a periodic unicritical polynomial $P(t) = t^d + c$ of type $(0, m)$ and every $d$-th
root of unity $\beta \ne 1$, the critical orbit $\boldsymbol{c}_P$ belongs to
$\mathcal{M}_{0,m}$ and is a fixed point of $F_{0,m}$. -/
theorem criticalOrbitSeq_mem_moduliSubspace_zero_and_isFixedPt
    {d : ℕ} {c : ℂ} {m : ℕ+} (hP : IsUnicriticalOfType d c 0 m)
    {β : ℂ} (hβd : β ^ d = 1) (hβ1 : β ≠ 1) :
    ∃ hmem : criticalOrbitSeq (unicriticalPoly d c) ∈ moduliSubspace β 0 m,
      IsFixedPt (moduliMap d β hP.two_le hβd hβ1 0 m)
        ⟨criticalOrbitSeq (unicriticalPoly d c), hmem⟩ := by
  have hd : 2 ≤ d := hP.two_le
  have hβ0 : β ≠ 0 := rootOfUnity_ne_zero (by omega) hβd
  let orb := criticalOrbitSeq (unicriticalPoly d c)
  have horbP : orb ∈ preperSubspace 0 m := isSeqPreperiodicType_iff.mp hP.isSeqPreperiodicType
  have horb_m : orb m = 0 :=
    (criticalOrbitSeq_unicriticalPoly_mem_preperSubspace_zero_iff (by omega) c m).mp horbP
  have horbH : orb ∈ hyperSubspace β 0 m := (mem_hyperSubspace_zero_iff hβ0).mpr horb_m
  have hmem : orb ∈ moduliSubspace β 0 m := mem_moduliSubspace_iff.mpr ⟨horbP, horbH⟩
  refine ⟨hmem, Subtype.ext ?_⟩
  rw [coe_moduliMap_apply, kochSeqMap_eq_iff hβ0 hβ1]
  refine ⟨mem_hyperSubspace_iff.mp horbH, fun i hi ↦ ?_⟩
  change criticalOrbitSeq (unicriticalPoly d c) i =
    seqAtZero (criticalOrbitSeq (unicriticalPoly d c)) ((i : ℕ) - 1) ^ d +
      criticalOrbitSeq (unicriticalPoly d c) 1
  conv_lhs =>
    rw [← seqAtZero_pnat (criticalOrbitSeq (unicriticalPoly d c)) i,
      show (i : ℕ) = ((i : ℕ) - 1) + 1 by omega,
      seqAtZero_criticalOrbitSeq_succ]
  rw [eval_unicriticalPoly, criticalOrbitSeq_unicriticalPoly_one (by omega)]

/-- Converse realization for $k \ge 1$: if $P(t) = t^d + c$ has exact type $(k, m)$ with
$k \ge 1$, there exists a unique $d$-th root of unity $\beta \ne 1$ for which
$\boldsymbol{c}_P \in \mathcal{M}_{k,m}$ is a fixed point of $F_{k,m}$. -/
theorem existsUnique_rootOfUnity_fixedPt_of_isUnicriticalOfExactType
    {d : ℕ} {c : ℂ} {k : ℕ} {m : ℕ+}
    (hP : IsUnicriticalOfExactType d c k m) (hk : 1 ≤ k) :
    ∃! β : ℂ, ∃ (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
      (hmem : criticalOrbitSeq (unicriticalPoly d c) ∈ moduliSubspace β k m),
      IsFixedPt (moduliMap d β hP.two_le hβd hβ1 k m)
        ⟨criticalOrbitSeq (unicriticalPoly d c), hmem⟩ := by
  have hd : 2 ≤ d := hP.two_le
  let P := unicriticalPoly d c
  let orb := criticalOrbitSeq P
  have hex : IsSeqExactType orb k m := hP.isSeqExactType
  have hpow_eq : seqAtZero orb (k + (m : ℕ)) ^ d = seqAtZero orb k ^ d := by
    let ik1 : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
    have hper := (isSeqPreperiodicType_iff_forall.mp hex.1) ik1 le_rfl
    rw [← seqAtZero_pnat orb (ik1 + m), ← seqAtZero_pnat orb ik1, PNat.add_coe,
      show (ik1 : ℕ) = k + 1 from rfl, show k + 1 + (m : ℕ) = (k + (m : ℕ)) + 1 by omega,
      seqAtZero_criticalOrbitSeq_succ, seqAtZero_criticalOrbitSeq_succ,
      eval_unicriticalPoly, eval_unicriticalPoly, add_left_inj] at hper
    exact hper
  have hne : seqAtZero orb (k + (m : ℕ)) ≠ seqAtZero orb k := hex.seqAtZero_add_period_ne hk
  have hkm_ne0 : seqAtZero orb (k + (m : ℕ)) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : d ≠ 0), eq_comm, pow_eq_zero_iff (by omega : d ≠ 0)] at hpow_eq
    exact hne (h0.trans hpow_eq.symm)
  let β₀ : ℂ := seqAtZero orb k / seqAtZero orb (k + (m : ℕ))
  have hβ₀d : β₀ ^ d = 1 := by
    dsimp only [β₀]
    rw [div_pow, ← hpow_eq, div_self (pow_ne_zero d hkm_ne0)]
  have hβ₀1 : β₀ ≠ 1 := by
    dsimp only [β₀]
    rw [ne_eq, div_eq_one_iff_eq hkm_ne0]
    exact hne.symm
  have hβ₀0 : β₀ ≠ 0 := rootOfUnity_ne_zero (by omega) hβ₀d
  have horbH : orb ∈ hyperSubspace β₀ k m := by
    rw [mem_hyperSubspace_iff]
    dsimp only [β₀]
    rw [div_mul_cancel₀ _ hkm_ne0, sub_self]
  have hmem₀ : orb ∈ moduliSubspace β₀ k m :=
    mem_moduliSubspace_iff.mpr ⟨hex.mem_preperSubspace, horbH⟩
  have hfix₀ : IsFixedPt (moduliMap d β₀ hd hβ₀d hβ₀1 k m) ⟨orb, hmem₀⟩ := by
    apply Subtype.ext
    rw [coe_moduliMap_apply, kochSeqMap_eq_iff hβ₀0 hβ₀1]
    refine ⟨mem_hyperSubspace_iff.mp horbH, fun i hi ↦ ?_⟩
    change criticalOrbitSeq (unicriticalPoly d c) i =
      seqAtZero (criticalOrbitSeq (unicriticalPoly d c)) ((i : ℕ) - 1) ^ d +
        criticalOrbitSeq (unicriticalPoly d c) 1
    conv_lhs =>
      rw [← seqAtZero_pnat (criticalOrbitSeq (unicriticalPoly d c)) i,
        show (i : ℕ) = ((i : ℕ) - 1) + 1 by omega,
        seqAtZero_criticalOrbitSeq_succ]
    rw [eval_unicriticalPoly, criticalOrbitSeq_unicriticalPoly_one (by omega)]
  refine ⟨β₀, ⟨hβ₀d, hβ₀1, hmem₀, hfix₀⟩, fun β₁ ⟨_, _, hmem₁, _⟩ ↦ ?_⟩
  have hrel₁ := sub_eq_zero.mp (mem_hyperSubspace_iff.mp (mem_moduliSubspace_iff.mp hmem₁).2)
  exact eq_div_of_mul_eq hkm_ne0 hrel₁

/-- Sharp converse characterization for all $(k, m) \in \mathbb{N} \times \mathbb{N}^*$: if
$P(t) = t^d + c$ has exact type $(k', m')$, then $\boldsymbol{c}_P$ is a fixed point of
$F_{k,m}$ in $\mathcal{M}_{k,m}$ for some $d$-th root of unity $\beta \ne 1$ if and only if
$(k', m') \preceq (k, m)$. -/
theorem exists_rootOfUnity_fixedPt_iff_kochPairLE {d : ℕ} {c : ℂ} {k' k : ℕ} {m' m : ℕ+}
    (hP : IsUnicriticalOfExactType d c k' m') :
    (∃ (β : ℂ) (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
      (hmem : criticalOrbitSeq (unicriticalPoly d c) ∈ moduliSubspace β k m),
      IsFixedPt (moduliMap d β hP.two_le hβd hβ1 k m)
        ⟨criticalOrbitSeq (unicriticalPoly d c), hmem⟩) ↔
      KochPairLE (k', m') (k, m) := by
  constructor
  · rintro ⟨β, hβd, hβ1, hmem, hfix⟩
    exact (fixedPt_moduliMap_isUnicriticalOfExactType_and_kochPairLE hfix hP.isSeqExactType).2
  · intro hle
    by_cases hk'0 : k' = 0
    · subst hk'0
      obtain ⟨β, hβd, hβ1⟩ := exists_rootOfUnity_ne_one hP.two_le
      obtain ⟨hmem', hfix'⟩ :=
        criticalOrbitSeq_mem_moduliSubspace_zero_and_isFixedPt hP.isUnicriticalOfType hβd hβ1
      have hsub := (kochPairLE_iff_moduliSubspace_le hP.two_le hβd hβ1 0 m' k m).mp hle
      refine ⟨β, hβd, hβ1, hsub hmem', ?_⟩
      change moduliMap d β hP.two_le hβd hβ1 k m
        (Submodule.inclusion hsub ⟨_, hmem'⟩) = Submodule.inclusion hsub ⟨_, hmem'⟩
      rw [moduliMap_inclusion_eq d β hP.two_le hβd hβ1 hsub, hfix'.eq]
    · obtain ⟨β, ⟨hβd, hβ1, hmem', hfix'⟩, -⟩ :=
        existsUnique_rootOfUnity_fixedPt_of_isUnicriticalOfExactType hP (by omega)
      have hsub := (kochPairLE_iff_moduliSubspace_le hP.two_le hβd hβ1 k' m' k m).mp hle
      refine ⟨β, hβd, hβ1, hsub hmem', ?_⟩
      change moduliMap d β hP.two_le hβd hβ1 k m
        (Submodule.inclusion hsub ⟨_, hmem'⟩) = Submodule.inclusion hsub ⟨_, hmem'⟩
      rw [moduliMap_inclusion_eq d β hP.two_le hβd hβ1 hsub, hfix'.eq]

/-- Concrete witness that $P(t) = t^2 - 1$ has non-exact type $(1, 2)$ (with exact type
$(0, 2) \npreceq (1, 2)$), yet $\boldsymbol{c}_P = (-1, 0, -1, 0, \dots)$ is not a fixed point
of $F_{1,2}$ for any quadratic root of unity $\beta \ne 1$. -/
theorem isUnicriticalOfType_two_neg_one_one_two :
    IsUnicriticalOfType 2 (-1) 1 2 ∧
      ¬ ∃ β : ℂ, β ^ 2 = 1 ∧ β ≠ 1 ∧
        IsFixedPt (kochSeqMap 2 β 1 2) (criticalOrbitSeq (unicriticalPoly 2 (-1))) := by
  have horb0 : criticalOrbitSeq (unicriticalPoly 2 (-1)) ∈ preperSubspace 0 2 := by
    rw [criticalOrbitSeq_unicriticalPoly_mem_preperSubspace_zero_iff (by omega)]
    simp [iterate_succ_apply']
  have htype : IsUnicriticalOfType 2 (-1) 1 2 :=
    ⟨le_rfl, IsSeqPreperiodicType.mono horb0 (Nat.zero_le 1) dvd_rfl⟩
  refine ⟨htype, ?_⟩
  rintro ⟨β, hβ2, hβ1, hfix⟩
  have hmem := fixedPt_kochSeqMap_mem_moduliSubspace (by omega) hβ2 hβ1 1 2 hfix
  have hrel := mem_hyperSubspace_iff.mp (mem_moduliSubspace_iff.mp hmem).2
  have hc1 : seqAtZero (criticalOrbitSeq (unicriticalPoly 2 (-1))) 1 = -1 := by
    simp [seqAtZero_criticalOrbitSeq]
  have hc3 : seqAtZero (criticalOrbitSeq (unicriticalPoly 2 (-1))) (1 + ((2 : ℕ+) : ℕ)) = -1 := by
    change seqAtZero (criticalOrbitSeq (unicriticalPoly 2 (-1))) 3 = -1
    simp [seqAtZero_criticalOrbitSeq, iterate_succ_apply']
  rw [hc3, hc1] at hrel
  have hβ_neg1 : β = -1 := by
    have hfac : (β - 1) * (β + 1) = 0 := by linear_combination hβ2
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hβ1))
  rw [hβ_neg1] at hrel
  norm_num at hrel

/-- Position of fixed points relative to $\Delta_{k,m}$: for a fixed point $\mathbf{z} \in
\mathcal{M}_{k,m}$ of $F_{k,m}$ of exact type $(k', m')$, one has $\mathbf{z} \in \Delta_{k,m}$
if and only if $(k', m') \prec (k, m)$. -/
theorem fixedPt_mem_deltaSet_iff_kochPairLT
    {d : ℕ} {β : ℂ} {hd : 2 ≤ d} {hβd : β ^ d = 1} {hβ1 : β ≠ 1}
    {k k' : ℕ} {m m' : ℕ+} {z : ↥(moduliSubspace β k m)}
    (hz : IsFixedPt (moduliMap d β hd hβd hβ1 k m) z)
    (hex : IsSeqExactType (z : ℕ+ → ℂ) k' m') :
    z ∈ deltaSet β k m ↔ KochPairLT (k', m') (k, m) := by
  have horb := fixedPt_moduliMap_eq_criticalOrbitSeq hz
  have hle := (fixedPt_moduliMap_isUnicriticalOfExactType_and_kochPairLE hz hex).2
  rw [kochPairLT_iff]
  constructor
  · intro hdelta
    refine ⟨hle, ?_⟩
    rcases mem_deltaSet_iff.mp hdelta with ⟨i, j, hij, hj_le, hzij⟩
    have hpre_ij : IsSeqPreperiodicType (z : ℕ+ → ℂ)
        ((i : ℕ) - 1) ⟨(j : ℕ) - (i : ℕ), by omega⟩ := by
      rw [horb] at hzij ⊢
      exact criticalOrbitSeq_isSeqPreperiodicType_of_eq _ hij hzij
    have hk'_le : k' ≤ (i : ℕ) - 1 := hex.le_of_isSeqPreperiodicType hpre_ij
    have hm'_dvd : (m' : ℕ) ∣ ((j : ℕ) - (i : ℕ)) := hex.dvd_of_isSeqPreperiodicType hpre_ij
    have hm'_le : (m' : ℕ) ≤ (j : ℕ) - (i : ℕ) := Nat.le_of_dvd (by omega) hm'_dvd
    intro heq
    injection heq with hk_eq hm_eq
    subst hk_eq hm_eq
    by_cases hik : (i : ℕ) ≤ k'
    · have := i.pos; omega
    · omega
  · rintro ⟨_, hne⟩
    have hk'_le : k' ≤ k := hle.fst_le
    have hm'_le : (m' : ℕ) ≤ (m : ℕ) := hle.snd_le
    have hsum_le : k' + 1 + (m' : ℕ) ≤ k + (m : ℕ) := by
      by_cases hkeq : k' = k
      · subst hkeq
        have hm'_lt : (m' : ℕ) < (m : ℕ) :=
          lt_of_le_of_ne hm'_le fun hm_eq ↦ hne (Prod.ext rfl (Subtype.ext hm_eq))
        omega
      · omega
    let i : ℕ+ := ⟨k' + 1, Nat.succ_pos k'⟩
    let j : ℕ+ := i + m'
    rw [mem_deltaSet_iff]
    refine ⟨i, j, by rw [PNat.add_coe]; exact Nat.lt_add_of_pos_right m'.pos,
      by rw [PNat.add_coe]; exact hsum_le, ?_⟩
    exact ((isSeqPreperiodicType_iff_forall.mp hex.1) i le_rfl).symm

/-- Post-critical set form: for a fixed point $\mathbf{z} \in \mathcal{M}_{k,m}$ of $F_{k,m}$
of exact type $(k', m')$, $\mathbf{z} \in PC(F_{k,m})$ if and only if $(k', m') \prec (k, m)$.
-/
theorem fixedPt_mem_postCriticalSet_moduliMap_iff_kochPairLT
    {d : ℕ} {β : ℂ} {hd : 2 ≤ d} {hβd : β ^ d = 1} {hβ1 : β ≠ 1}
    {k k' : ℕ} {m m' : ℕ+} {z : ↥(moduliSubspace β k m)}
    (hz : IsFixedPt (moduliMap d β hd hβd hβ1 k m) z)
    (hex : IsSeqExactType (z : ℕ+ → ℂ) k' m') :
    z ∈ postCriticalSet (moduliMap d β hd hβd hβ1 k m) ↔ KochPairLT (k', m') (k, m) := by
  rw [postCriticalSet_moduliMap_eq_deltaSet]
  exact fixedPt_mem_deltaSet_iff_kochPairLT hz hex

/-- A fixed point $\mathbf{z} \in \mathcal{M}_{k,m}$ of $F_{k,m}$ lies outside $PC(F_{k,m})$ if
and only if $\mathbf{z}$ has exact type $(k, m)$. -/
theorem fixedPt_notMem_postCriticalSet_moduliMap_iff_isSeqExactType
    {d : ℕ} {β : ℂ} {hd : 2 ≤ d} {hβd : β ^ d = 1} {hβ1 : β ≠ 1}
    {k : ℕ} {m : ℕ+} {z : ↥(moduliSubspace β k m)}
    (hz : IsFixedPt (moduliMap d β hd hβd hβ1 k m) z) :
    z ∉ postCriticalSet (moduliMap d β hd hβd hβ1 k m) ↔ IsSeqExactType (z : ℕ+ → ℂ) k m := by
  obtain ⟨⟨k', m'⟩, ⟨hex, _, hle⟩, _⟩ := existsUnique_fixedPt_moduliMap_exactType hz
  rw [fixedPt_mem_postCriticalSet_moduliMap_iff_kochPairLT hz hex, kochPairLT_iff, not_and,
    not_not]
  constructor
  · intro h
    rcases Prod.mk.inj (h hle) with ⟨rfl, rfl⟩
    exact hex
  · intro hex_km _
    obtain ⟨rfl, rfl⟩ := hex.unique hex_km
    rfl

theorem fixedPt_apply_ne_zero_of_notMem_postCriticalSet
    {d : ℕ} {β : ℂ} {hd : 2 ≤ d} {hβd : β ^ d = 1} {hβ1 : β ≠ 1}
    {k : ℕ} {m : ℕ+} {z : ↥(moduliSubspace β k m)}
    (hz : IsFixedPt (moduliMap d β hd hβd hβ1 k m) z)
    (hnpc : z ∉ postCriticalSet (moduliMap d β hd hβd hβ1 k m))
    {i : ℕ+} (hi : (i : ℕ) ≤ k + (m : ℕ) - 1) :
    (z : ℕ+ → ℂ) i ≠ 0 := by
  intro hzi
  apply hnpc
  apply criticalValueSet_subset_postCriticalSet
  rw [mem_criticalValueSet_iff]
  refine ⟨z, ?_, hz.eq⟩
  rw [criticalSet_moduliMap]
  exact ⟨i, hi, hzi⟩

end PostcriticallyFiniteOrbits

/-! ### Sections 4.2.1 and 4.2.2: Dual basis $\{\omega_i\}$ and transpose $L^*$ -/

section DualDerivative

/-- Coordinate linear form $\omega_i \in \mathcal{M}_{k,m}^*$ ($i \ge 1$) sending
$\mathbf{v} \in \mathcal{M}_{k,m}$ to $v_i$. -/
def omegaForm (β : ℂ) (k : ℕ) (m : ℕ+) (i : ℕ+) :
    Module.Dual ℂ ↥(moduliSubspace β k m) :=
  (seqAtZeroLinear (i : ℕ)).comp (moduliSubspace β k m).subtype

lemma omegaForm_def (β : ℂ) (k : ℕ) (m : ℕ+) (i : ℕ+) :
    omegaForm β k m i = (seqAtZeroLinear (i : ℕ)).comp (moduliSubspace β k m).subtype := by
  rfl

@[simp] lemma omegaForm_apply (β : ℂ) (k : ℕ) (m : ℕ+) (i : ℕ+)
    (v : ↥(moduliSubspace β k m)) :
    omegaForm β k m i v = (v : ℕ+ → ℂ) i := by
  simp [omegaForm]

/-- Zero-extended coordinate linear form $\omega_n \in \mathcal{M}_{k,m}^*$ ($n \in \mathbb{N}$),
with $\omega_0 = 0$ and $\omega_n = \omega_{\langle n, \dots\rangle}$ for $n \ge 1$. -/
def omegaFormNat (β : ℂ) (k : ℕ) (m : ℕ+) (n : ℕ) :
    Module.Dual ℂ ↥(moduliSubspace β k m) :=
  (seqAtZeroLinear n).comp (moduliSubspace β k m).subtype

lemma omegaFormNat_def (β : ℂ) (k : ℕ) (m : ℕ+) (n : ℕ) :
    omegaFormNat β k m n = (seqAtZeroLinear n).comp (moduliSubspace β k m).subtype := by
  rfl

@[simp] lemma omegaFormNat_apply (β : ℂ) (k : ℕ) (m : ℕ+) (n : ℕ)
    (v : ↥(moduliSubspace β k m)) :
    omegaFormNat β k m n v = seqAtZero (v : ℕ+ → ℂ) n := by
  simp [omegaFormNat]

@[simp] lemma omegaFormNat_zero (β : ℂ) (k : ℕ) (m : ℕ+) :
    omegaFormNat β k m 0 = 0 := by
  ext v; simp

@[simp] lemma omegaFormNat_pnat (β : ℂ) (k : ℕ) (m : ℕ+) (i : ℕ+) :
    omegaFormNat β k m (i : ℕ) = omegaForm β k m i := by rfl

lemma omegaFormNat_of_pos (β : ℂ) (k : ℕ) (m : ℕ+) {n : ℕ} (hn : 0 < n) :
    omegaFormNat β k m n = omegaForm β k m ⟨n, hn⟩ := by rfl

lemma omegaForm_add_period (β : ℂ) (k : ℕ) (m : ℕ+) {i : ℕ+} (hi : k + 1 ≤ (i : ℕ)) :
    omegaForm β k m (i + m) = omegaForm β k m i := by
  ext v
  rw [omegaForm_apply, omegaForm_apply]
  exact (mem_preperSubspace_iff.mp (mem_moduliSubspace_iff.mp v.2).1) i hi

lemma omegaFormNat_add_mul (β : ℂ) (k : ℕ) (m : ℕ+) {n : ℕ} (hn : k + 1 ≤ n) (t : ℕ) :
    omegaFormNat β k m (n + t * (m : ℕ)) = omegaFormNat β k m n := by
  ext v
  rw [omegaFormNat_apply, omegaFormNat_apply]
  exact seqAtZero_add_mul_of_mem_preperSubspace (mem_moduliSubspace_iff.mp v.2).1 hn t

lemma omegaFormNat_add_period_of_gt (β : ℂ) (k : ℕ) (m : ℕ+) {n : ℕ} (hn : k + 1 ≤ n) :
    omegaFormNat β k m (n + (m : ℕ)) = omegaFormNat β k m n := by
  simpa using omegaFormNat_add_mul β k m hn 1

lemma smul_omegaFormNat_add_period (β : ℂ) (k : ℕ) (m : ℕ+) :
    β • omegaFormNat β k m (k + (m : ℕ)) = omegaFormNat β k m k := by
  ext v
  simpa [sub_eq_zero] using mem_hyperSubspace_iff.mp (mem_moduliSubspace_iff.mp v.2).2

lemma omegaFormNat_add_period_eq {β : ℂ} (hβ0 : β ≠ 0) (k : ℕ) (m : ℕ+) :
    omegaFormNat β k m (k + (m : ℕ)) =
      if k = 0 then 0 else β⁻¹ • omegaFormNat β k m k := by
  have hsmul := smul_omegaFormNat_add_period β k m
  split_ifs with hk
  · subst hk
    rw [zero_add, omegaFormNat_zero] at hsmul
    rw [zero_add]
    exact (smul_eq_zero.mp hsmul).resolve_left hβ0
  · rw [← hsmul, inv_smul_smul₀ hβ0]

lemma omegaForm_zero_period {β : ℂ} (hβ0 : β ≠ 0) (m : ℕ+) :
    omegaForm β 0 m m = 0 := by
  simpa using omegaFormNat_add_period_eq hβ0 0 m

/-- Basis $\{\omega_1, \dots, \omega_{k+m-1}\}$ of the dual space $\mathcal{M}_{k,m}^*$. -/
noncomputable def omegaBasis (β : ℂ) (hβ0 : β ≠ 0) (k : ℕ) (m : ℕ+) :
    Module.Basis (Fin (k + (m : ℕ) - 1)) ℂ (Module.Dual ℂ ↥(moduliSubspace β k m)) :=
  ((Pi.basisFun ℂ (Fin (k + (m : ℕ) - 1))).map (moduliCoordEquiv β hβ0 k m).symm).dualBasis

lemma omegaBasis_def (β : ℂ) (hβ0 : β ≠ 0) (k : ℕ) (m : ℕ+) :
    omegaBasis β hβ0 k m =
      ((Pi.basisFun ℂ (Fin (k + (m : ℕ) - 1))).map
        (moduliCoordEquiv β hβ0 k m).symm).dualBasis := by rfl

@[simp] theorem omegaBasis_apply (β : ℂ) (hβ0 : β ≠ 0) (k : ℕ) (m : ℕ+)
    (r : Fin (k + (m : ℕ) - 1)) :
    omegaBasis β hβ0 k m r = omegaForm β k m ⟨r.1 + 1, Nat.succ_pos r.1⟩ := by
  ext v
  rw [omegaBasis_def, Module.Basis.dualBasis_apply, Module.Basis.map_repr,
    LinearEquiv.symm_symm, LinearEquiv.trans_apply, Pi.basisFun_repr,
    moduliCoordEquiv_apply]
  exact (omegaForm_apply β k m ⟨r.1 + 1, Nat.succ_pos r.1⟩ v).symm

lemma omegaBasis_repr_apply (β : ℂ) (hβ0 : β ≠ 0) (k : ℕ) (m : ℕ+)
    (φ : Module.Dual ℂ ↥(moduliSubspace β k m)) (r : Fin (k + (m : ℕ) - 1)) :
    (omegaBasis β hβ0 k m).repr φ r =
      φ ((moduliCoordEquiv β hβ0 k m).symm (Pi.single r 1)) := by
  rw [omegaBasis_def, Module.Basis.dualBasis_repr, Module.Basis.map_apply, Pi.basisFun_apply]

theorem finrank_dual_moduliSubspace {β : ℂ} (hβ0 : β ≠ 0) (k : ℕ) (m : ℕ+) :
    Module.finrank ℂ (Module.Dual ℂ ↥(moduliSubspace β k m)) = k + (m : ℕ) - 1 := by
  rw [Module.finrank_eq_card_basis (omegaBasis β hβ0 k m), Fintype.card_fin]

/-- Derivative scalar coefficient $\delta_n = d z_n^{d-1}$ for $n \ge 1$, with $\delta_0 = 0$.
-/
def deltaCoeff (d : ℕ) (z : ℕ+ → ℂ) (n : ℕ) : ℂ :=
  if h : 0 < n then (d : ℂ) * (z ⟨n, h⟩) ^ (d - 1) else 0

lemma deltaCoeff_def (d : ℕ) (z : ℕ+ → ℂ) (n : ℕ) :
    deltaCoeff d z n = if h : 0 < n then (d : ℂ) * (z ⟨n, h⟩) ^ (d - 1) else 0 := by rfl

@[simp] lemma deltaCoeff_zero (d : ℕ) (z : ℕ+ → ℂ) :
    deltaCoeff d z 0 = 0 := by rfl

@[simp] lemma deltaCoeff_pnat (d : ℕ) (z : ℕ+ → ℂ) (i : ℕ+) :
    deltaCoeff d z (i : ℕ) = (d : ℂ) * (z i) ^ (d - 1) := by
  rw [deltaCoeff_def]
  split_ifs with h <;> [rfl; exact absurd i.pos h]

lemma deltaCoeff_of_pos (d : ℕ) (z : ℕ+ → ℂ) {n : ℕ} (hn : 0 < n) :
    deltaCoeff d z n = (d : ℂ) * (z ⟨n, hn⟩) ^ (d - 1) := by
  rw [deltaCoeff_def]; split_ifs; rfl

lemma deltaCoeff_eq_mul_seqAtZero_pow {d : ℕ} (hd : 2 ≤ d) (z : ℕ+ → ℂ) (n : ℕ) :
    deltaCoeff d z n = (d : ℂ) * seqAtZero z n ^ (d - 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [zero_pow (by omega : d - 1 ≠ 0)]
  · rw [deltaCoeff_of_pos d z (Nat.pos_of_ne_zero hn),
      seqAtZero_of_pos z (Nat.pos_of_ne_zero hn)]

lemma deltaCoeff_pnat_ne_zero_iff {d : ℕ} (hd : 2 ≤ d) (z : ℕ+ → ℂ) (i : ℕ+) :
    deltaCoeff d z (i : ℕ) ≠ 0 ↔ z i ≠ 0 := by
  rw [deltaCoeff_pnat, mul_ne_zero_iff, pow_ne_zero_iff (by omega : d - 1 ≠ 0)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Nat.cast_ne_zero.mpr (by omega), h⟩⟩

lemma deltaCoeff_eq_eval_derivative_unicriticalPoly (d : ℕ) (c : ℂ) (z : ℕ+ → ℂ) (i : ℕ+) :
    deltaCoeff d z (i : ℕ) = (unicriticalPoly d c).derivative.eval (z i) := by
  rw [deltaCoeff_pnat, eval_derivative_unicriticalPoly]

lemma deltaCoeff_add_mul_of_mem_preperSubspace {k : ℕ} {m : ℕ+} {z : ℕ+ → ℂ}
    (hz : z ∈ preperSubspace k m) {d : ℕ} (hd : 2 ≤ d) {n : ℕ} (hn : k + 1 ≤ n) (t : ℕ) :
    deltaCoeff d z (n + t * (m : ℕ)) = deltaCoeff d z n := by
  rw [deltaCoeff_eq_mul_seqAtZero_pow hd, deltaCoeff_eq_mul_seqAtZero_pow hd,
    seqAtZero_add_mul_of_mem_preperSubspace hz hn t]

lemma deltaCoeff_smul_omegaFormNat_add_period {d : ℕ} (hd : 2 ≤ d) {β : ℂ} (hβd : β ^ d = 1)
    {k : ℕ} {m : ℕ+} (z : ↥(moduliSubspace β k m)) :
    deltaCoeff d (z : ℕ+ → ℂ) k • omegaFormNat β k m k =
      deltaCoeff d (z : ℕ+ → ℂ) (k + (m : ℕ)) • omegaFormNat β k m (k + (m : ℕ)) := by
  have hβ0 : β ≠ 0 := rootOfUnity_ne_zero (by omega) hβd
  by_cases hk0 : k = 0
  · subst hk0
    rw [deltaCoeff_zero, zero_smul, zero_add, omegaFormNat_pnat,
      omegaForm_zero_period hβ0 m, smul_zero]
  · have hz_rel := sub_eq_zero.mp (mem_hyperSubspace_iff.mp (mem_moduliSubspace_iff.mp z.2).2)
    rw [deltaCoeff_eq_mul_seqAtZero_pow hd _ k,
      deltaCoeff_eq_mul_seqAtZero_pow hd _ (k + (m : ℕ)),
      ← smul_omegaFormNat_add_period β k m, ← hz_rel, smul_smul, mul_pow]
    have hscal :
        (d : ℂ) * (β ^ (d - 1) * seqAtZero (z : ℕ+ → ℂ) (k + (m : ℕ)) ^ (d - 1)) * β =
          (d : ℂ) * seqAtZero (z : ℕ+ → ℂ) (k + (m : ℕ)) ^ (d - 1) := by
      calc (d : ℂ) * (β ^ (d - 1) * seqAtZero (z : ℕ+ → ℂ) (k + (m : ℕ)) ^ (d - 1)) * β
          = (d : ℂ) * seqAtZero (z : ℕ+ → ℂ) (k + (m : ℕ)) ^ (d - 1) * (β ^ (d - 1) * β) := by
            ring
        _ = (d : ℂ) * seqAtZero (z : ℕ+ → ℂ) (k + (m : ℕ)) ^ (d - 1) := by
            rw [← pow_succ, show d - 1 + 1 = d by omega, hβd, mul_one]
    rw [hscal]

/-- Linearized derivative endomorphism $L = D_{\mathbf{z}} F_{k,m} \in
\mathrm{End}_{\mathbb{C}}(\mathcal{M}_{k,m})$. -/
noncomputable def moduliDerivLinear (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1)
    (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+) (z : ↥(moduliSubspace β k m)) :
    Module.End ℂ ↥(moduliSubspace β k m) :=
  (fderiv ℂ (moduliMap d β hd hβd hβ1 k m) z).toLinearMap

lemma moduliDerivLinear_def (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) (z : ↥(moduliSubspace β k m)) :
    moduliDerivLinear d β hd hβd hβ1 k m z =
      (fderiv ℂ (moduliMap d β hd hβd hβ1 k m) z).toLinearMap := by rfl

@[simp] lemma moduliDerivLinear_apply (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1)
    (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+) (z v : ↥(moduliSubspace β k m)) :
    moduliDerivLinear d β hd hβd hβ1 k m z v =
      fderiv ℂ (moduliMap d β hd hβd hβ1 k m) z v := by rfl

theorem coe_moduliDerivLinear_apply (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1)
    (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+) (z v : ↥(moduliSubspace β k m)) :
    ((moduliDerivLinear d β hd hβd hβ1 k m z v : ↥(moduliSubspace β k m)) : ℕ+ → ℂ) =
      projHyper β k m (powerShiftDeriv d z v) :=
  coe_fderiv_moduliMap_apply d β hd hβd hβ1 k m z v

theorem hasEigenvalue_dualMap_moduliDerivLinear_iff (d : ℕ) (β : ℂ) (hd : 2 ≤ d)
    (hβd : β ^ d = 1) (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+) (z : ↥(moduliSubspace β k m)) (μ : ℂ) :
    Module.End.HasEigenvalue (moduliDerivLinear d β hd hβd hβ1 k m z).dualMap μ ↔
      Module.End.HasEigenvalue (moduliDerivLinear d β hd hβd hβ1 k m z) μ :=
  Module.End.hasEigenvalue_dualMap_iff _ μ

theorem hasFixedPtEigenvalue_moduliMap_iff_dualMap (d : ℕ) (β : ℂ) (hd : 2 ≤ d)
    (hβd : β ^ d = 1) (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+) (z : ↥(moduliSubspace β k m)) (μ : ℂ) :
    HasFixedPtEigenvalue (moduliMap d β hd hβd hβ1 k m) z μ ↔
      IsFixedPt (moduliMap d β hd hβd hβ1 k m) z ∧
        Module.End.HasEigenvalue (moduliDerivLinear d β hd hβd hβ1 k m z).dualMap μ := by
  rw [hasFixedPtEigenvalue_iff, ← moduliDerivLinear_def,
    hasEigenvalue_dualMap_moduliDerivLinear_iff]

/-- Restriction compatibility of the derivative: whenever $\mathcal{M}_{k',m'} \subseteq
\mathcal{M}_{k,m}$, $D_{\mathbf{z}} F_{k,m}$ restricts on $\mathcal{M}_{k',m'}$ to
$D_{\mathbf{z}} F_{k',m'}$. -/
theorem moduliDerivLinear_inclusion_eq (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1)
    (hβ1 : β ≠ 1) {k' k : ℕ} {m' m : ℕ+}
    (hle : moduliSubspace β k' m' ≤ moduliSubspace β k m)
    (z v : ↥(moduliSubspace β k' m')) :
    moduliDerivLinear d β hd hβd hβ1 k m
        (Submodule.inclusion hle z) (Submodule.inclusion hle v) =
      Submodule.inclusion hle (moduliDerivLinear d β hd hβd hβ1 k' m' z v) := by
  have hβ0 : β ≠ 0 := rootOfUnity_ne_zero (by omega) hβd
  let w := moduliDerivLinear d β hd hβd hβ1 k' m' z v
  apply Subtype.ext
  rw [coe_moduliDerivLinear_apply, Submodule.coe_inclusion, Submodule.coe_inclusion,
    Submodule.coe_inclusion]
  have hw_eq : (w : ℕ+ → ℂ) = projHyper β k' m' (powerShiftDeriv d z v) :=
    coe_moduliDerivLinear_apply d β hd hβd hβ1 k' m' z v
  have hwH : (w : ℕ+ → ℂ) ∈ hyperSubspace β k m :=
    moduliSubspace_le_hyperSubspace β k m (hle w.2)
  have hdiff : (w : ℕ+ → ℂ) - powerShiftDeriv d z v ∈ constSubspace := by
    rw [hw_eq, mem_constSubspace_iff]
    intro i j
    simp [projHyper_apply]
  have hker : projHyper β k m ((w : ℕ+ → ℂ) - powerShiftDeriv d z v) = 0 := by
    rw [← LinearMap.mem_ker, ker_projHyper hβ1]
    exact hdiff
  rw [map_sub, projHyper_eq_self_of_mem hβ0 hwH, sub_eq_zero] at hker
  exact hker.symm

/-- Explicit action of the transpose $L^* = (D_{\mathbf{z}} F_{k,m})^*$ on $\omega_1$. -/
theorem dualMap_moduliDerivLinear_omegaForm_one (d : ℕ) (β : ℂ) (hd : 2 ≤ d)
    (hβd : β ^ d = 1) (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+) (z : ↥(moduliSubspace β k m)) :
    (moduliDerivLinear d β hd hβd hβ1 k m z).dualMap (omegaForm β k m 1) =
      if k = 0 then
        -deltaCoeff d (z : ℕ+ → ℂ) ((m : ℕ) - 1) • omegaFormNat β k m ((m : ℕ) - 1)
      else
        -((β - 1)⁻¹) •
          ((β * deltaCoeff d (z : ℕ+ → ℂ) (k + (m : ℕ) - 1)) •
            omegaFormNat β k m (k + (m : ℕ) - 1) -
            deltaCoeff d (z : ℕ+ → ℂ) (k - 1) • omegaFormNat β k m (k - 1)) := by
  ext v
  rw [LinearMap.dualMap_apply, omegaForm_apply, coe_moduliDerivLinear_apply, projHyper_apply,
    powerShiftDeriv_apply_one, zero_sub, projHyperShift_def]
  split_ifs with hk
  · subst hk
    rw [powerShiftDeriv_apply_eq, ← deltaCoeff_eq_mul_seqAtZero_pow hd]
    simp [smul_eq_mul]
  · let ikm : ℕ+ := ⟨k + (m : ℕ), Nat.add_pos_left (Nat.pos_of_ne_zero hk) _⟩
    let ik : ℕ+ := ⟨k, Nat.pos_of_ne_zero hk⟩
    have h1 : seqAtZero (powerShiftDeriv d z v) (k + (m : ℕ)) =
        deltaCoeff d (z : ℕ+ → ℂ) (k + (m : ℕ) - 1) *
          seqAtZero (v : ℕ+ → ℂ) (k + (m : ℕ) - 1) := by
      refine (seqAtZero_pnat (powerShiftDeriv d z v) ikm).trans ?_
      rw [powerShiftDeriv_apply_eq, ← deltaCoeff_eq_mul_seqAtZero_pow hd]
      rfl
    have h2 : seqAtZero (powerShiftDeriv d z v) k =
        deltaCoeff d (z : ℕ+ → ℂ) (k - 1) * seqAtZero (v : ℕ+ → ℂ) (k - 1) := by
      refine (seqAtZero_pnat (powerShiftDeriv d z v) ik).trans ?_
      rw [powerShiftDeriv_apply_eq, ← deltaCoeff_eq_mul_seqAtZero_pow hd]
      rfl
    rw [h1, h2]
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, omegaFormNat_apply,
      smul_eq_mul, div_eq_mul_inv]
    ring

/-- Explicit action of the transpose $L^* = (D_{\mathbf{z}} F_{k,m})^*$ on $\omega_i$ for all
$i \in \mathbb{N}_+$. -/
theorem dualMap_moduliDerivLinear_omegaForm_eq (d : ℕ) (β : ℂ) (hd : 2 ≤ d)
    (hβd : β ^ d = 1) (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+) (z : ↥(moduliSubspace β k m)) (i : ℕ+) :
    (moduliDerivLinear d β hd hβd hβ1 k m z).dualMap (omegaForm β k m i) =
      deltaCoeff d (z : ℕ+ → ℂ) ((i : ℕ) - 1) • omegaFormNat β k m ((i : ℕ) - 1) +
        (moduliDerivLinear d β hd hβd hβ1 k m z).dualMap (omegaForm β k m 1) := by
  ext v
  simp only [LinearMap.dualMap_apply, LinearMap.add_apply, LinearMap.smul_apply,
    omegaForm_apply, omegaFormNat_apply, coe_moduliDerivLinear_apply, projHyper_apply,
    powerShiftDeriv_apply_one, zero_sub, smul_eq_mul]
  rw [powerShiftDeriv_apply_eq, ← deltaCoeff_eq_mul_seqAtZero_pow hd, sub_eq_add_neg]

/-- Explicit action of the transpose $L^* = (D_{\mathbf{z}} F_{k,m})^*$ on $\omega_i$ for
$i \ge 2$: $L^*\omega_i = \delta_{i-1} \omega_{i-1} + L^*\omega_1$. -/
theorem dualMap_moduliDerivLinear_omegaForm_of_two_le (d : ℕ) (β : ℂ) (hd : 2 ≤ d)
    (hβd : β ^ d = 1) (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+) (z : ↥(moduliSubspace β k m))
    {i : ℕ+} (hi : 2 ≤ (i : ℕ)) :
    (moduliDerivLinear d β hd hβd hβ1 k m z).dualMap (omegaForm β k m i) =
      deltaCoeff d (z : ℕ+ → ℂ) ((i : ℕ) - 1) •
          omegaForm β k m ⟨(i : ℕ) - 1, by omega⟩ +
        (moduliDerivLinear d β hd hβd hβ1 k m z).dualMap (omegaForm β k m 1) := by
  rw [dualMap_moduliDerivLinear_omegaForm_eq, omegaFormNat_of_pos _ _ _ (by omega)]

/-- Shift-by-$1$ form of $L^*$ on $\omega_{i+1}$ for all $i \in \mathbb{N}_+$:
$L^*\omega_{i+1} = \delta_i \omega_i + L^*\omega_1$. -/
theorem dualMap_moduliDerivLinear_omegaForm_succ (d : ℕ) (β : ℂ) (hd : 2 ≤ d)
    (hβd : β ^ d = 1) (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+) (z : ↥(moduliSubspace β k m)) (i : ℕ+) :
    (moduliDerivLinear d β hd hβd hβ1 k m z).dualMap (omegaForm β k m (i + 1)) =
      deltaCoeff d (z : ℕ+ → ℂ) (i : ℕ) • omegaForm β k m i +
        (moduliDerivLinear d β hd hβd hβ1 k m z).dualMap (omegaForm β k m 1) := by
  rw [dualMap_moduliDerivLinear_omegaForm_eq, PNat.add_coe,
    show ((1 : ℕ+) : ℕ) = 1 from rfl, Nat.add_sub_cancel, omegaFormNat_pnat]

end DualDerivative

end Papers.arxiv_2110_09340

end
