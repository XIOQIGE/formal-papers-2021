module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavle Saksida, "Discrete nonlinear Fourier
   transforms and their inverses", arXiv:2112.08257, https://arxiv.org/abs/2112.08257, DOI:
   https://doi.org/10.1088/1361-6420/ac73ae. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_08257.SpikeStep

/-!
# Nonlinear Fourier Transform $\mathcal{F}^D$ and Reduced Transform $\mathcal{F}^D_r$

Definition of the nonlinear Fourier transform $\mathcal{F}^D[u](z)$ of a finite sum of Dirac delta
functions via the $\varepsilon \to 0^+$ limit of $\mathcal{F}[u_\varepsilon](z)$, gap-product,
adjoint-phase, and polar representations, the reduced transform $\mathcal{F}^D_r[u](z)$, and
$L\mathrm{SU}(2)$ membership in Section 3 of Pavle Saksida, *Discrete nonlinear Fourier transforms
and their inverses*, `arXiv:2112.08257` (`main.tex`), proved under
standard Lean axioms.

## Main declarations

- **Forward delta transform**: `deltaTransform`, `tendsto_aknsTransform_spikeStep`,
  `deltaTransform_eq_gap_prod`, `limUnder_aknsTransform_spikeStep`, `deltaTransform_eq_conj_prod`,
  `deltaTransform_eq_adPhase_prod`, `deltaTransform_eq_polar_prod`, `memLSU2_deltaTransform`.
- **Reduced delta transform**: `reducedDeltaTransform`, `reducedDeltaTransform_snoc`,
  `reducedDeltaTransform_succ_eq_last_mul_init`, `phaseMatrix_neg_one_mul_deltaTransform`,
  `deltaTransform_eq_phaseMatrix_mul_reducedDeltaTransform`, `memLSU2_reducedDeltaTransform`.

## Source correspondence

- Section 3, Definition 1 (lines 466--473), Proposition 1 (lines 476--492), Corollary 1 (, ,
  lines 499--519), and reduced transform (lines 526--530).

## Formalization Notes

None.
-/

public section

open Complex Filter Finset Function MeasureTheory Set
open scoped Interval Matrix Real Topology

namespace Papers.arxiv_2112_08257

private lemma continuous_qsuMatrix_uncurry : Continuous (fun p : ℂ × ℂ ↦ qsuMatrix p.1 p.2) := by
  simp_rw [qsuMatrix_def]; refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  fin_cases i <;> fin_cases j <;> dsimp [Matrix.of_apply] <;> fun_prop

private lemma continuous_phaseMatrix_right (t : ℝ) : Continuous (phaseMatrix t) := by
  rw [show phaseMatrix t = fun z : ℝ ↦
      qsuMatrix (Complex.exp (Real.pi * Complex.I * t * z)) 0 from funext (phaseMatrix_def t)]
  exact continuous_qsuMatrix_uncurry.comp
    (f := fun z : ℝ ↦ (Complex.exp (Real.pi * Complex.I * t * z), (0 : ℂ))) (by fun_prop)

/-! ### 4. Forward Delta Transform, Product Formulas, and Reduced Delta Transform -/

section DeltaTransform

/-- Nonlinear Fourier transform $\mathcal{F}^D[u](z) = \lim_{\varepsilon \to 0^+}
\mathcal{F}[u_\varepsilon](z)$ of $\sum_{n=0}^{N-1} u_n \delta_{x_n}$. -/
noncomputable def deltaTransform {N : ℕ} (x : Fin N → ℝ) (u : Fin N → ℂ) (z : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ limUnder (𝓝[>] (0 : ℝ)) (fun ε ↦ aknsTransform (spikeStep ε x u) z i j)

/-- Definitional unfolding of `deltaTransform`. -/
theorem deltaTransform_def {N : ℕ} (x : Fin N → ℝ) (u : Fin N → ℂ) (z : ℝ) :
    deltaTransform x u z = Matrix.of fun i j ↦
      limUnder (𝓝[>] (0 : ℝ)) (fun ε ↦ aknsTransform (spikeStep ε x u) z i j) := by rfl

/-- Entrywise `limUnder` characterization of `deltaTransform x u z`. -/
theorem deltaTransform_apply {N : ℕ} (x : Fin N → ℝ) (u : Fin N → ℂ) (z : ℝ) (i j : Fin 2) :
    deltaTransform x u z i j =
      limUnder (𝓝[>] (0 : ℝ)) (fun ε ↦ aknsTransform (spikeStep ε x u) z i j) := by rfl

/-- Convergence of `aknsTransform (spikeStep ε x u) z` as $\varepsilon \to 0^+$ to the ordered
gap-product matrix. -/
theorem tendsto_aknsTransform_spikeStep {N : ℕ} {x : Fin N → ℝ} (hx_mono : StrictMono x)
    (hx_mem : ∀ n, x n ∈ Ioo (0 : ℝ) 1) (u : Fin N → ℂ) (z : ℝ) :
    Tendsto (fun ε : ℝ ↦ aknsTransform (spikeStep ε x u) z) (𝓝[>] 0)
      (𝓝 (((List.finRange N).reverse.map fun n ↦
        phaseMatrix (deltaGap x n.succ) z * rotMatrix (u n)).prod *
        phaseMatrix (deltaGap x 0) z)) := by
  have hprod : ∀ L : List (Fin N), Tendsto (fun ε : ℝ ↦
      (L.map fun n ↦ spikeFreeFactor x n.succ ε z * spikeRotFactor (u n) ε z).prod) (𝓝 0)
      (𝓝 ((L.map fun n ↦ phaseMatrix (deltaGap x n.succ) z * rotMatrix (u n)).prod)) := fun L ↦ by
    induction L with
    | nil => simp
    | cons n L ih =>
      simpa using ((tendsto_spikeFreeFactor x n.succ z).mul
        (tendsto_spikeRotFactor (u n) z)).mul ih
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_le_deltaGap hx_mono hx_mem
  refine (tendsto_nhdsWithin_of_tendsto_nhds
    ((hprod (List.finRange N).reverse).mul (tendsto_spikeFreeFactor x 0 z))).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε hε
  exact (aknsTransform_spikeStep hx_mono hx_mem u hε.1
    (fun n ↦ lt_of_lt_of_le hε.2 (hδ n)) z).symm

/-- Gap-product formula $\mathcal{F}^D[u](z) = \bigl(\prod_{n=N-1}^0 E(\Delta x_{n+1}, z)
R(u_n)\bigr) E(\Delta x_0, z)$ for strictly increasing poles in `(0, 1)`. -/
theorem deltaTransform_eq_gap_prod {N : ℕ} {x : Fin N → ℝ} (hx_mono : StrictMono x)
    (hx_mem : ∀ n, x n ∈ Ioo (0 : ℝ) 1) (u : Fin N → ℂ) (z : ℝ) :
    deltaTransform x u z =
      ((List.finRange N).reverse.map fun n ↦
        phaseMatrix (deltaGap x n.succ) z * rotMatrix (u n)).prod *
        phaseMatrix (deltaGap x 0) z := by
  have ht := tendsto_aknsTransform_spikeStep hx_mono hx_mem u z
  ext i j; rw [deltaTransform_apply]
  exact (((continuous_apply j).comp (continuous_apply i)).tendsto _ |>.comp ht).limUnder_eq

/-- Matrix-level `limUnder` identity for `aknsTransform (spikeStep ε x u) z`. -/
theorem limUnder_aknsTransform_spikeStep {N : ℕ} {x : Fin N → ℝ} (hx_mono : StrictMono x)
    (hx_mem : ∀ n, x n ∈ Ioo (0 : ℝ) 1) (u : Fin N → ℂ) (z : ℝ) :
    limUnder (𝓝[>] (0 : ℝ)) (fun ε ↦ aknsTransform (spikeStep ε x u) z) =
      deltaTransform x u z := by
  rw [deltaTransform_eq_gap_prod hx_mono hx_mem u z]
  exact (tendsto_aknsTransform_spikeStep hx_mono hx_mem u z).limUnder_eq

@[simp, grind =] theorem deltaTransform_zero_len (x : Fin 0 → ℝ) (u : Fin 0 → ℂ) (z : ℝ) :
    deltaTransform x u z = phaseMatrix 1 z := by
  rw [deltaTransform_eq_gap_prod (Subsingleton.strictMono x) (fun n ↦ Fin.elim0 n) u z]; simp

/-- Conjugated pole-product formula
$\mathcal{F}^D[u](z) = E(1, z) \prod_{n=N-1}^0 E(-x_n, z) R(u_n) E(x_n, z)$. -/
theorem deltaTransform_eq_conj_prod {N : ℕ} {x : Fin N → ℝ} (hx_mono : StrictMono x)
    (hx_mem : ∀ n, x n ∈ Ioo (0 : ℝ) 1) (u : Fin N → ℂ) (z : ℝ) :
    deltaTransform x u z = phaseMatrix 1 z * ((List.finRange N).reverse.map fun n ↦
      phaseMatrix (-x n) z * rotMatrix (u n) * phaseMatrix (x n) z).prod := by
  rw [deltaTransform_eq_gap_prod hx_mono hx_mem u z]
  have hind : ∀ k : ℕ, (hk : k ≤ N) →
      (((List.finRange N).take k).reverse.map fun n ↦
        phaseMatrix (deltaGap x n.succ) z * rotMatrix (u n)).prod * phaseMatrix (deltaGap x 0) z =
      phaseMatrix (deltaExtPole x (⟨k, by omega⟩ : Fin (N + 1)).succ) z *
        (((List.finRange N).take k).reverse.map fun n ↦
          phaseMatrix (-x n) z * rotMatrix (u n) * phaseMatrix (x n) z).prod := fun k hk ↦ by
    induction k with
    | zero => simp [deltaGap_def]
    | succ k ih =>
      have hklt : k < (List.finRange N).length := by rw [List.length_finRange]; omega
      let nk : Fin N := ⟨k, by omega⟩
      have hgap : phaseMatrix (deltaGap x nk.succ) z =
          phaseMatrix (deltaExtPole x nk.succ.succ) z * phaseMatrix (-x nk) z := by
        rw [deltaGap_def, show nk.succ.castSucc = nk.castSucc.succ by ext; simp,
          deltaExtPole_succ_castSucc, phaseMatrix_sub_left]
      rw [List.take_succ_eq_append_getElem hklt, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
        List.getElem_finRange]
      change (phaseMatrix (deltaGap x nk.succ) z * rotMatrix (u nk)) * _ *
          phaseMatrix (deltaGap x 0) z = phaseMatrix (deltaExtPole x nk.succ.succ) z *
          ((phaseMatrix (-x nk) z * rotMatrix (u nk) * phaseMatrix (x nk) z) * _)
      rw [mul_assoc (phaseMatrix (deltaGap x nk.succ) z * rotMatrix (u nk)), ih (by omega),
        show (⟨k, by omega⟩ : Fin (N + 1)).succ = nk.castSucc.succ from rfl,
        deltaExtPole_succ_castSucc, hgap]; simp only [mul_assoc]
  have htop := hind N le_rfl
  have htake : (List.finRange N).take N = List.finRange N := by simp [List.length_finRange]
  rwa [show (⟨N, by omega⟩ : Fin (N + 1)).succ = Fin.last (N + 1) by ext; simp,
    deltaExtPole_last, htake] at htop

/-- Adjoint phase-conjugation product formula
$\mathcal{F}^D[u](z) = E(1, z) \prod_{n=N-1}^0 \mathrm{Ad}_{E(-x_n, z)} R(u_n)$. -/
theorem deltaTransform_eq_adPhase_prod {N : ℕ} {x : Fin N → ℝ} (hx_mono : StrictMono x)
    (hx_mem : ∀ n, x n ∈ Ioo (0 : ℝ) 1) (u : Fin N → ℂ) (z : ℝ) :
    deltaTransform x u z = phaseMatrix 1 z *
      ((List.finRange N).reverse.map fun n ↦ adPhase (-x n) z (rotMatrix (u n))).prod := by
  rw [deltaTransform_eq_conj_prod hx_mono hx_mem u z]
  congr 2; exact List.map_congr_left fun n _ ↦ by simp [adPhase_def]

/-- Explicit polar-coordinate `qsuMatrix` product representation of $\mathcal{F}^D[u](z)$. -/
theorem deltaTransform_eq_polar_prod {N : ℕ} {x : Fin N → ℝ} (hx_mono : StrictMono x)
    (hx_mem : ∀ n, x n ∈ Ioo (0 : ℝ) 1) {u : Fin N → ℂ} {r φ : Fin N → ℝ}
    (hr : ∀ n, 0 ≤ r n) (hu : ∀ n, u n = (r n : ℂ) * Complex.exp (Complex.I * φ n)) (z : ℝ) :
    deltaTransform x u z = phaseMatrix 1 z * ((List.finRange N).reverse.map fun n ↦
      qsuMatrix (Real.cos (r n)) (Complex.exp (-2 * Real.pi * Complex.I * x n * z) *
        (Complex.exp (Complex.I * φ n) * Real.sin (r n)))).prod := by
  rw [deltaTransform_eq_adPhase_prod hx_mono hx_mem u z]
  congr 2; refine List.map_congr_left fun n _ ↦ ?_
  rw [hu n, rotMatrix_polar (hr n), adPhase_qsuMatrix]; congr 3; push_cast; ring

/-- Reduced delta nonlinear Fourier transform
$\mathcal{F}^D_r[u](z) = \prod_{n=N-1}^0 \mathrm{Ad}_{E(-x_n, z)} R(u_n)$. -/
noncomputable def reducedDeltaTransform {N : ℕ} (x : Fin N → ℝ) (u : Fin N → ℂ) (z : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ((List.finRange N).reverse.map fun n ↦ adPhase (-x n) z (rotMatrix (u n))).prod

/-- Definitional unfolding of `reducedDeltaTransform`. -/
theorem reducedDeltaTransform_def {N : ℕ} (x : Fin N → ℝ) (u : Fin N → ℂ) (z : ℝ) :
    reducedDeltaTransform x u z =
      ((List.finRange N).reverse.map fun n ↦ adPhase (-x n) z (rotMatrix (u n))).prod := by rfl

@[simp, grind =] theorem reducedDeltaTransform_zero_len (x : Fin 0 → ℝ) (u : Fin 0 → ℂ) (z : ℝ) :
    reducedDeltaTransform x u z = 1 := by simp [reducedDeltaTransform_def]
@[simp, grind =] theorem reducedDeltaTransform_zero_weights {N : ℕ} (x : Fin N → ℝ) (z : ℝ) :
    reducedDeltaTransform x 0 z = 1 := by
  rw [reducedDeltaTransform_def]; exact List.prod_eq_one fun _ h ↦ by
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp h; simp

private lemma finRange_succ_reverse_local (m : ℕ) :
    (List.finRange (m + 1)).reverse =
      Fin.last m :: ((List.finRange m).reverse.map Fin.castSucc) := by
  suffices List.finRange (m + 1) = (List.finRange m).map Fin.castSucc ++ [Fin.last m] by
    rw [this, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_reverse]
  refine List.ext_getElem (by simp) fun i h₁ _ ↦ ?_
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ (by simpa using h₁)) with hi | rfl
  · rw [List.getElem_append_left (by simpa using hi)]; simp
  · rw [List.getElem_append_right (by simp)]; simp [Fin.last]

@[simp, grind =] theorem reducedDeltaTransform_snoc {N : ℕ} (x₀ : Fin N → ℝ) (y : ℝ)
    (u₀ : Fin N → ℂ) (w : ℂ) (z : ℝ) :
    reducedDeltaTransform (Fin.snoc x₀ y) (Fin.snoc u₀ w) z =
      adPhase (-y) z (rotMatrix w) * reducedDeltaTransform x₀ u₀ z := by
  rw [reducedDeltaTransform_def, reducedDeltaTransform_def, finRange_succ_reverse_local,
    List.map_cons, List.prod_cons, Fin.snoc_last, Fin.snoc_last, List.map_map]
  congr 2; exact List.map_congr_left fun k _ ↦ by simp

/-- Leftward peeling of the `Fin.last N` factor from `reducedDeltaTransform x u z`. -/
theorem reducedDeltaTransform_succ_eq_last_mul_init {N : ℕ} (x : Fin (N + 1) → ℝ)
    (u : Fin (N + 1) → ℂ) (z : ℝ) :
    reducedDeltaTransform x u z = adPhase (-x (Fin.last N)) z (rotMatrix (u (Fin.last N))) *
      reducedDeltaTransform (Fin.init x) (Fin.init u) z := by
  conv_lhs => rw [← Fin.snoc_init_self x, ← Fin.snoc_init_self u]
  exact reducedDeltaTransform_snoc _ _ _ _ z

@[simp] theorem reducedDeltaTransform_mem_specialUnitaryGroup {N : ℕ} (x : Fin N → ℝ)
    (u : Fin N → ℂ) (z : ℝ) :
    reducedDeltaTransform x u z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [reducedDeltaTransform_def]; exact Submonoid.list_prod_mem _ fun _ h ↦ by
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp h
    exact adPhase_mem_specialUnitaryGroup (-x n) z (rotMatrix_mem_specialUnitaryGroup (u n))

/-- Every value `reducedDeltaTransform x u z` belongs to `qsuSubalgebra`. -/
theorem reducedDeltaTransform_mem_qsuSubalgebra {N : ℕ} (x : Fin N → ℝ) (u : Fin N → ℂ) (z : ℝ) :
    reducedDeltaTransform x u z ∈ qsuSubalgebra :=
  mem_qsuSubalgebra_of_mem_specialUnitaryGroup
    (reducedDeltaTransform_mem_specialUnitaryGroup x u z)

/-- Continuity of `reducedDeltaTransform x u` in the spectral parameter `z : ℝ`. -/
theorem continuous_reducedDeltaTransform {N : ℕ} (x : Fin N → ℝ) (u : Fin N → ℂ) :
    Continuous (reducedDeltaTransform x u) := by
  suffices ∀ L : List (Fin N),
      Continuous (fun z : ℝ ↦ (L.map fun n ↦ adPhase (-x n) z (rotMatrix (u n))).prod) from
    this (List.finRange N).reverse
  intro L; induction L with
  | nil => simpa using continuous_const
  | cons n L ih =>
    simp_rw [List.map_cons, List.prod_cons]; refine Continuous.mul ?_ ih
    simp_rw [adPhase_def, neg_neg]
    exact ((continuous_phaseMatrix_right (-x n)).mul continuous_const).mul
      (continuous_phaseMatrix_right (x n))

private lemma memLSU2_of_continuous_of_mem_su2 {Φ : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hcont : Continuous Φ) (hsu : ∀ z : ℝ, Φ z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    MemLSU2 Φ := by
  rw [memLSU2_iff]; refine ⟨hsu, ?_, ?_⟩
  · refine MemLp.of_bound
      (((continuous_apply 0).comp ((continuous_apply 0).comp hcont)).aestronglyMeasurable) 1
      (Eventually.of_forall fun z ↦ ?_)
    nlinarith [norm_sq_add_norm_sq_eq_one_of_mem_specialUnitaryGroup (hsu z),
      norm_nonneg (Φ z 0 0), sq_nonneg ‖Φ z 0 1‖]
  · refine MemLp.of_bound
      (((continuous_apply 1).comp ((continuous_apply 0).comp hcont)).aestronglyMeasurable) 1
      (Eventually.of_forall fun z ↦ ?_)
    nlinarith [norm_sq_add_norm_sq_eq_one_of_mem_specialUnitaryGroup (hsu z),
      norm_nonneg (Φ z 0 1), sq_nonneg ‖Φ z 0 0‖]

/-- Membership of `reducedDeltaTransform x u` in `MemLSU2`. -/
theorem memLSU2_reducedDeltaTransform {N : ℕ} (x : Fin N → ℝ) (u : Fin N → ℂ) :
    MemLSU2 (reducedDeltaTransform x u) :=
  memLSU2_of_continuous_of_mem_su2 (continuous_reducedDeltaTransform x u)
    (reducedDeltaTransform_mem_specialUnitaryGroup x u)

/-- Factorization $\mathcal{F}^D[u](z) = E(1, z) \mathcal{F}^D_r[u](z)$. -/
theorem deltaTransform_eq_phaseMatrix_mul_reducedDeltaTransform {N : ℕ} {x : Fin N → ℝ}
    (hx_mono : StrictMono x) (hx_mem : ∀ n, x n ∈ Ioo (0 : ℝ) 1) (u : Fin N → ℂ) (z : ℝ) :
    deltaTransform x u z = phaseMatrix 1 z * reducedDeltaTransform x u z :=
  deltaTransform_eq_adPhase_prod hx_mono hx_mem u z

/-- Gauge reduction $E(-1, z) \mathcal{F}^D[u](z) = \mathcal{F}^D_r[u](z)$. -/
theorem phaseMatrix_neg_one_mul_deltaTransform {N : ℕ} {x : Fin N → ℝ} (hx_mono : StrictMono x)
    (hx_mem : ∀ n, x n ∈ Ioo (0 : ℝ) 1) (u : Fin N → ℂ) (z : ℝ) :
    phaseMatrix (-1) z * deltaTransform x u z = reducedDeltaTransform x u z := by
  rw [deltaTransform_eq_phaseMatrix_mul_reducedDeltaTransform hx_mono hx_mem u z, ← mul_assoc,
    phaseMatrix_mul_phaseMatrix, neg_add_cancel, phaseMatrix_zero_left, one_mul]

/-- Pointwise $\mathrm{SU}(2)$ membership of `deltaTransform x u z`. -/
theorem deltaTransform_mem_specialUnitaryGroup {N : ℕ} {x : Fin N → ℝ} (hx_mono : StrictMono x)
    (hx_mem : ∀ n, x n ∈ Ioo (0 : ℝ) 1) (u : Fin N → ℂ) (z : ℝ) :
    deltaTransform x u z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [deltaTransform_eq_phaseMatrix_mul_reducedDeltaTransform hx_mono hx_mem u z]
  exact Submonoid.mul_mem _ (phaseMatrix_mem_specialUnitaryGroup 1 z)
    (reducedDeltaTransform_mem_specialUnitaryGroup x u z)

/-- Loop-group membership `MemLSU2 (deltaTransform x u)` for strictly increasing poles in
`(0, 1)`. -/
theorem memLSU2_deltaTransform {N : ℕ} {x : Fin N → ℝ} (hx_mono : StrictMono x)
    (hx_mem : ∀ n, x n ∈ Ioo (0 : ℝ) 1) (u : Fin N → ℂ) : MemLSU2 (deltaTransform x u) := by
  have heq := funext (deltaTransform_eq_phaseMatrix_mul_reducedDeltaTransform hx_mono hx_mem u)
  exact memLSU2_of_continuous_of_mem_su2
    (heq ▸ (continuous_phaseMatrix_right 1).mul (continuous_reducedDeltaTransform x u))
    (deltaTransform_mem_specialUnitaryGroup hx_mono hx_mem u)

end DeltaTransform

end Papers.arxiv_2112_08257

end
