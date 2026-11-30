import OMAStatements.S_mo_481920

namespace MO481920

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped Topology ENNReal BigOperators

/-! ### 1. Standard multivariate Gaussian and orthogonal invariance -/

/-- The standard `n`-dimensional Gaussian measure `N(0, I_n)` on `Fin n → ℝ`. -/
noncomputable abbrev gaussPi (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n => gaussianReal 0 1

instance gaussPi_isProbabilityMeasure (n : ℕ) : IsProbabilityMeasure (gaussPi n) := by
  unfold gaussPi
  infer_instance

/-- Evaluating a single coordinate of `gaussPi n` has law `gaussianReal 0 1`. -/
private lemma integral_eval_gaussPi {n : ℕ} (i : Fin n) (f : ℝ → ℝ)
    (hf : AEStronglyMeasurable f (gaussianReal 0 1)) :
    (∫ g : Fin n → ℝ, f (g i) ∂gaussPi n) = ∫ z : ℝ, f z ∂gaussianReal 0 1 := by
  have hmp := measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i
  have hmap : Measure.map (Function.eval i) (gaussPi n) = gaussianReal 0 1 := hmp.map_eq
  rw [← hmap, integral_map (measurable_pi_apply i).aemeasurable (hmap.symm ▸ hf)]

/-- Tonelli for a finite product of `ℝ≥0∞`-valued functions on a finite product measure. -/
private lemma lintegral_pi_prod {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    (f : Fin n → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ g : Fin n → ℝ, ∏ i : Fin n, f i (g i) ∂Measure.pi μ) =
      ∏ i : Fin n, ∫⁻ x : ℝ, f i x ∂μ i := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const, one_mul]
    have h1 : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ : Fin 0 => Set.univ) := by
      ext x; simp
    rw [h1, Measure.pi_pi]
    simp
  | succ m ih =>
    have hmp := measurePreserving_piFinSuccAbove μ (0 : Fin (m + 1))
    simp_rw [Fin.succAbove_zero] at hmp
    let F : ℝ × (Fin m → ℝ) → ℝ≥0∞ := fun p => f 0 p.1 * ∏ j : Fin m, f j.succ (p.2 j)
    have hF_meas : Measurable F :=
      ((hf 0).comp measurable_fst).mul
        (Finset.measurable_prod _ fun j _ => (hf j.succ).comp
          ((measurable_pi_apply j).comp measurable_snd))
    have hcomp :
        (∫⁻ g : Fin (m + 1) → ℝ, ∏ i : Fin (m + 1), f i (g i) ∂Measure.pi μ) =
          ∫⁻ p : ℝ × (Fin m → ℝ), F p
            ∂((μ 0).prod (Measure.pi fun j : Fin m => μ j.succ)) := by
      rw [← hmp.lintegral_comp hF_meas]
      congr 1
      funext g
      rw [Fin.prod_univ_succ]
      rfl
    rw [hcomp]
    have hprod_meas : Measurable (fun y : Fin m → ℝ => ∏ j : Fin m, f j.succ (y j)) :=
      Finset.measurable_prod _ fun j _ => (hf j.succ).comp (measurable_pi_apply j)
    have hmul := lintegral_prod_mul (μ := μ 0) (ν := Measure.pi fun j : Fin m => μ j.succ)
      (f := f 0) (g := fun y : Fin m → ℝ => ∏ j : Fin m, f j.succ (y j))
      (hf 0).aemeasurable hprod_meas.aemeasurable
    dsimp only [F]
    rw [hmul, ih (fun j => μ j.succ) (fun j => f j.succ) (fun j => hf j.succ), Fin.prod_univ_succ]

/-- The standard multivariate Gaussian is Lebesgue measure with the product Gaussian PDF density. -/
private lemma gaussPi_eq_withDensity (n : ℕ) :
    gaussPi n = (volume : Measure (Fin n → ℝ)).withDensity
      (fun g => ∏ i : Fin n, gaussianPDF 0 1 (g i)) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hind :
      Set.indicator (Set.univ.pi s) (fun g : Fin n → ℝ => ∏ i : Fin n, gaussianPDF 0 1 (g i)) =
        fun g => ∏ i : Fin n, (s i).indicator (gaussianPDF 0 1) (g i) := by
    funext g
    by_cases hg : g ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hg]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hg i trivial)]
    · rw [Set.indicator_of_notMem hg]
      simp only [Set.mem_univ_pi] at hg
      push Not at hg
      rcases hg with ⟨i, hi⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)
  rw [hind]
  change (∫⁻ g : Fin n → ℝ, ∏ i : Fin n, (s i).indicator (gaussianPDF 0 1) (g i)
      ∂Measure.pi (fun _ : Fin n => (volume : Measure ℝ))) = _
  rw [lintegral_pi_prod (fun _ : Fin n => (volume : Measure ℝ))
    (fun i => (s i).indicator (gaussianPDF 0 1))
    (fun i => (measurable_gaussianPDF 0 1).indicator (hs i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [lintegral_indicator (hs i), ← withDensity_apply _ (hs i),
    ← gaussianReal_of_var_ne_zero 0 one_ne_zero]

/-- The product Gaussian density depends only on the squared Euclidean norm `g ⬝ᵥ g`. -/
private lemma prod_gaussianPDF_eq_of_dot_eq {n : ℕ} {g₁ g₂ : Fin n → ℝ}
    (h : g₁ ⬝ᵥ g₁ = g₂ ⬝ᵥ g₂) :
    (∏ i : Fin n, gaussianPDF 0 1 (g₁ i)) = ∏ i : Fin n, gaussianPDF 0 1 (g₂ i) := by
  have hform : ∀ g : Fin n → ℝ,
      (∏ i : Fin n, gaussianPDF 0 1 (g i)) =
        ENNReal.ofReal ((√(2 * Real.pi))⁻¹ ^ n * Real.exp (-(g ⬝ᵥ g) / 2)) := by
    intro g
    simp only [gaussianPDF_def, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity)]
    congr 1
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum]
    congr 2
    rw [dotProduct, ← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hform g₁, hform g₂, h]

/-- If `Uᵀ * U = 1`, then `U * Uᵀ = 1`. -/
private lemma mul_transpose_eq_one_of_orth {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : Uᵀ * U = 1) : U * Uᵀ = 1 :=
  mul_eq_one_comm.mp hU

/-- An orthogonal matrix preserves dot products. -/
private lemma dotProduct_mulVec_orth {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : Uᵀ * U = 1) (x y : Fin n → ℝ) :
    (U *ᵥ x) ⬝ᵥ (U *ᵥ y) = x ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, hU, vecMul_one]

/-- An orthogonal matrix has determinant `±1`, hence `|U.det| = 1`. -/
private lemma abs_det_orth {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : Uᵀ * U = 1) : |U.det| = 1 := by
  have hsq : U.det ^ 2 = 1 := by
    calc
      U.det ^ 2 = U.det * U.det := sq _
      _ = Uᵀ.det * U.det := by rw [det_transpose]
      _ = (Uᵀ * U).det := (det_mul Uᵀ U).symm
      _ = 1 := by rw [hU, det_one]
  have h1 : |U.det| ^ 2 = 1 := by rw [sq_abs, hsq]
  nlinarith [abs_nonneg U.det]

/-- Multiplication by an orthogonal matrix as a measurable equivalence on `Fin n → ℝ`. -/
private def orthMeasurableEquiv {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (hU : Uᵀ * U = 1) : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) where
  toFun := U.mulVec
  invFun := Uᵀ.mulVec
  left_inv x := by rw [mulVec_mulVec, hU, one_mulVec]
  right_inv x := by rw [mulVec_mulVec, mul_transpose_eq_one_of_orth hU, one_mulVec]
  measurable_toFun := (Matrix.toLin' U).continuous_of_finiteDimensional.measurable
  measurable_invFun := (Matrix.toLin' Uᵀ).continuous_of_finiteDimensional.measurable

/-- Orthogonal matrices preserve Lebesgue measure on `Fin n → ℝ`. -/
private lemma volume_preserving_orth {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (hU : Uᵀ * U = 1) :
    MeasurePreserving (orthMeasurableEquiv U hU) (volume : Measure (Fin n → ℝ)) volume := by
  refine ⟨(orthMeasurableEquiv U hU).measurable, ?_⟩
  have hdet_abs : |LinearMap.det (Matrix.toLin' U)| = 1 := by
    rw [LinearMap.det_toLin']
    exact abs_det_orth hU
  have hdet_ne : LinearMap.det (Matrix.toLin' U) ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hdet_abs
    norm_num at hdet_abs
  have hmap := Real.map_linearMap_volume_pi_eq_smul_volume_pi hdet_ne
  change Measure.map (Matrix.toLin' U) volume = volume
  rw [hmap, abs_inv, hdet_abs, inv_one, ENNReal.ofReal_one, one_smul]

/-- Orthogonal matrices preserve the standard multivariate Gaussian `gaussPi n`. -/
private lemma measurePreserving_orth {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (hU : Uᵀ * U = 1) :
    MeasurePreserving (orthMeasurableEquiv U hU) (gaussPi n) (gaussPi n) := by
  let e := orthMeasurableEquiv U hU
  refine ⟨e.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply e.measurable hs, gaussPi_eq_withDensity,
    withDensity_apply _ (e.measurable hs), withDensity_apply _ hs]
  have hcomp :
      (∫⁻ g in e ⁻¹' s, ∏ i : Fin n, gaussianPDF 0 1 (g i) ∂volume) =
        ∫⁻ g in e ⁻¹' s, ∏ i : Fin n, gaussianPDF 0 1 ((e g) i) ∂volume := by
    refine setLIntegral_congr_fun (e.measurable hs) fun g _ => ?_
    exact prod_gaussianPDF_eq_of_dot_eq (dotProduct_mulVec_orth hU g g).symm
  rw [hcomp]
  exact (volume_preserving_orth U hU).setLIntegral_comp_preimage_emb e.measurableEmbedding
    (fun y : Fin n → ℝ => ∏ i : Fin n, gaussianPDF 0 1 (y i)) s

/-! ### 2. Diagonal reduction and sign-flip cancellation -/

/-- The diagonalized objective with positive weights `lam` and direction `w`. -/
private noncomputable def diagObjective {n : ℕ} (lam w : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, lam i * w i ^ 2) -
    ∫ g : Fin n → ℝ, (∑ i : Fin n, lam i * w i * g i) ^ 2 /
      (1 + ∑ k : Fin n, lam k * g k ^ 2) ∂gaussPi n

/-- Reducing `objective u X` to `diagObjective lam w` whenever `X = U * diagonal lam * Uᵀ`
with `Uᵀ * U = 1` and `w = Uᵀ *ᵥ u`. -/
private lemma objective_eq_diagObjective {n : ℕ} (u : Fin n → ℝ)
    (X U : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (hU : Uᵀ * U = 1) (hX : X = U * diagonal lam * Uᵀ) :
    OMA.S_mo_481920.objective u X = diagObjective lam (Uᵀ *ᵥ u) := by
  unfold OMA.S_mo_481920.objective diagObjective
  set w : Fin n → ℝ := Uᵀ *ᵥ u
  have hXu : X *ᵥ u = U *ᵥ (diagonal lam *ᵥ w) := by
    rw [hX, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
  have hquad_u : (X *ᵥ u) ⬝ᵥ u = ∑ i : Fin n, lam i * w i ^ 2 := by
    have h1 : (U *ᵥ (diagonal lam *ᵥ w)) ⬝ᵥ u = (diagonal lam *ᵥ w) ⬝ᵥ (Uᵀ *ᵥ u) := by
      rw [dotProduct_comm, dotProduct_mulVec]
      have huU : u ᵥ* U = Uᵀ *ᵥ u := by simpa using (vecMul_transpose Uᵀ u)
      rw [huU, dotProduct_comm]
    rw [hXu, h1]
    change (diagonal lam *ᵥ w) ⬝ᵥ w = _
    simp only [dotProduct, mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hquad_u]
  congr 1
  rw [← (measurePreserving_orth U hU).integral_comp']
  congr 1
  funext g
  have hnum : (X *ᵥ u) ⬝ᵥ (U *ᵥ g) = ∑ i : Fin n, lam i * w i * g i := by
    rw [hXu, dotProduct_mulVec_orth hU]
    simp only [dotProduct, mulVec_diagonal]
  have hden : (X *ᵥ (U *ᵥ g)) ⬝ᵥ (U *ᵥ g) = ∑ k : Fin n, lam k * g k ^ 2 := by
    have hXg : X *ᵥ (U *ᵥ g) = U *ᵥ (diagonal lam *ᵥ g) := by
      calc
        X *ᵥ (U *ᵥ g) = (X * U) *ᵥ g := mulVec_mulVec g X U
        _ = (U * diagonal lam * (Uᵀ * U)) *ᵥ g := by rw [hX, Matrix.mul_assoc]
        _ = (U * diagonal lam) *ᵥ g := by rw [hU, Matrix.mul_one]
        _ = U *ᵥ (diagonal lam *ᵥ g) := (mulVec_mulVec g U (diagonal lam)).symm
    rw [hXg, dotProduct_mulVec_orth hU]
    simp only [dotProduct, mulVec_diagonal]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  change ((X *ᵥ u) ⬝ᵥ (U *ᵥ g)) ^ 2 / (1 + (X *ᵥ (U *ᵥ g)) ⬝ᵥ (U *ᵥ g)) = _
  rw [hnum, hden]

/-- Every quadratic summand `lam i * w i * g i * (lam j * w j * g j) / (1 + ∑ k, lam k * g k ^ 2)`
is bounded and therefore integrable under `gaussPi n`. -/
private lemma integrable_quad_term {n : ℕ} (lam w : Fin n → ℝ)
    (hlam : ∀ k, 0 < lam k) (i j : Fin n) :
    Integrable (fun g : Fin n → ℝ =>
      (lam i * w i * g i) * (lam j * w j * g j) / (1 + ∑ k : Fin n, lam k * g k ^ 2))
      (gaussPi n) := by
  have hcont : Continuous (fun g : Fin n → ℝ =>
      (lam i * w i * g i) * (lam j * w j * g j) / (1 + ∑ k : Fin n, lam k * g k ^ 2)) := by
    refine Continuous.div ?_ ?_ fun g => ?_
    · exact ((continuous_const.mul (continuous_apply i)).mul
        (continuous_const.mul (continuous_apply j)))
    · exact continuous_const.add (continuous_finsetSum _ fun k _ =>
        continuous_const.mul ((continuous_apply k).pow 2))
    · have hsum : 0 ≤ ∑ k : Fin n, lam k * g k ^ 2 :=
        Finset.sum_nonneg fun k _ => mul_nonneg (hlam k).le (sq_nonneg _)
      linarith
  refine Integrable.of_bound hcont.aestronglyMeasurable
    (|w i| * |w j| * (lam i + lam j) / 2) (Eventually.of_forall fun g => ?_)
  set D : ℝ := 1 + ∑ k : Fin n, lam k * g k ^ 2
  have hsum_nonneg : ∀ k : Fin n, lam k * g k ^ 2 ≤ D := fun k => by
    have hk : lam k * g k ^ 2 ≤ ∑ m : Fin n, lam m * g m ^ 2 :=
      Finset.single_le_sum (fun m _ => mul_nonneg (hlam m).le (sq_nonneg _)) (Finset.mem_univ k)
    linarith
  have hD_pos : 0 < D := by
    have hsum : 0 ≤ ∑ k : Fin n, lam k * g k ^ 2 :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hlam k).le (sq_nonneg _)
    linarith
  have hprod_le : 2 * (lam i * |g i| * (lam j * |g j|)) ≤ (lam i + lam j) * D := by
    have hi : lam i * g i ^ 2 ≤ D := hsum_nonneg i
    have hj : lam j * g j ^ 2 ≤ D := hsum_nonneg j
    have h2 : 2 * (lam i * |g i| * (lam j * |g j|)) ≤
        lam j * (lam i * g i ^ 2) + lam i * (lam j * g j ^ 2) := by
      have hsq : 0 ≤ (|g i| - |g j|) ^ 2 := sq_nonneg _
      have hmul : 0 ≤ (lam i * lam j) * (|g i| - |g j|) ^ 2 :=
        mul_nonneg (mul_nonneg (hlam i).le (hlam j).le) hsq
      have hgi : |g i| ^ 2 = g i ^ 2 := sq_abs _
      have hgj : |g j| ^ 2 = g j ^ 2 := sq_abs _
      have hexp : lam j * (lam i * g i ^ 2) + lam i * (lam j * g j ^ 2) -
          2 * (lam i * |g i| * (lam j * |g j|)) = (lam i * lam j) * (|g i| - |g j|) ^ 2 := by
        rw [← hgi, ← hgj]; ring
      linarith
    have h3 : lam j * (lam i * g i ^ 2) ≤ lam j * D :=
      mul_le_mul_of_nonneg_left hi (hlam j).le
    have h4 : lam i * (lam j * g j ^ 2) ≤ lam i * D :=
      mul_le_mul_of_nonneg_left hj (hlam i).le
    linarith
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hD_pos, div_le_iff₀ hD_pos]
  calc
    |(lam i * w i * g i) * (lam j * w j * g j)|
        = |w i| * |w j| * (lam i * |g i| * (lam j * |g j|)) := by
          simp only [abs_mul, abs_of_pos (hlam i), abs_of_pos (hlam j)]
          ring
    _ ≤ |w i| * |w j| * ((lam i + lam j) * D / 2) := by
          gcongr
          linarith
    _ = |w i| * |w j| * (lam i + lam j) / 2 * D := by ring

/-- Off-diagonal terms vanish by sign-flip symmetry `g i ↦ -g i`. -/
private lemma integral_cross_term_eq_zero {n : ℕ} (lam w : Fin n → ℝ)
    {i j : Fin n} (hij : i ≠ j) :
    (∫ g : Fin n → ℝ,
      (lam i * w i * g i) * (lam j * w j * g j) / (1 + ∑ k : Fin n, lam k * g k ^ 2)
      ∂gaussPi n) = 0 := by
  let s : Fin n → ℝ := Function.update (fun _ => (1 : ℝ)) i (-1)
  let S : Matrix (Fin n) (Fin n) ℝ := diagonal s
  have hs_sq : ∀ k, s k * s k = 1 := fun k => by
    by_cases hk : k = i
    · subst hk; simp [s]
    · simp [s, hk]
  have hS : Sᵀ * S = 1 := by
    ext a b
    simp only [S, diagonal_transpose, diagonal_mul_diagonal, one_apply]
    by_cases hab : a = b
    · subst hab; simp [hs_sq]
    · simp [hab]
  have hI :
      (∫ g : Fin n → ℝ,
        (lam i * w i * g i) * (lam j * w j * g j) / (1 + ∑ k : Fin n, lam k * g k ^ 2)
        ∂gaussPi n) =
      -(∫ g : Fin n → ℝ,
        (lam i * w i * g i) * (lam j * w j * g j) / (1 + ∑ k : Fin n, lam k * g k ^ 2)
        ∂gaussPi n) := by
    conv_lhs => rw [← (measurePreserving_orth S hS).integral_comp']
    rw [← integral_neg]
    congr 1
    funext g
    change (lam i * w i * (S *ᵥ g) i) * (lam j * w j * (S *ᵥ g) j) /
        (1 + ∑ k : Fin n, lam k * ((S *ᵥ g) k) ^ 2) = _
    have hSi : (S *ᵥ g) i = -g i := by simp [S, s, mulVec_diagonal]
    have hSj : (S *ᵥ g) j = g j := by simp [S, s, mulVec_diagonal, hij.symm]
    have hSk : ∀ k, ((S *ᵥ g) k) ^ 2 = g k ^ 2 := fun k => by
      simp only [S, mulVec_diagonal]
      have : (s k * g k) ^ 2 = (s k * s k) * g k ^ 2 := by ring
      rw [this, hs_sq k, one_mul]
    simp_rw [hSi, hSj, hSk]
    ring
  linarith

/-- After eliminating cross terms, `diagObjective lam w` splits into a weighted sum over `i`. -/
private lemma diagObjective_eq_sum {n : ℕ} (lam w : Fin n → ℝ) (hlam : ∀ k, 0 < lam k) :
    diagObjective lam w =
      ∑ i : Fin n, w i ^ 2 *
        ∫ g : Fin n → ℝ,
          lam i * (1 + ∑ k ∈ Finset.univ.erase i, lam k * g k ^ 2) /
            (1 + ∑ k : Fin n, lam k * g k ^ 2) ∂gaussPi n := by
  unfold diagObjective
  have hexpand :
      (∫ g : Fin n → ℝ, (∑ i : Fin n, lam i * w i * g i) ^ 2 /
          (1 + ∑ k : Fin n, lam k * g k ^ 2) ∂gaussPi n) =
        ∑ i : Fin n, ∫ g : Fin n → ℝ,
          (lam i * w i * g i) ^ 2 / (1 + ∑ k : Fin n, lam k * g k ^ 2) ∂gaussPi n := by
    have hsq : ∀ g : Fin n → ℝ,
        (∑ i : Fin n, lam i * w i * g i) ^ 2 / (1 + ∑ k : Fin n, lam k * g k ^ 2) =
          ∑ i : Fin n, ∑ j : Fin n,
            (lam i * w i * g i) * (lam j * w j * g j) /
              (1 + ∑ k : Fin n, lam k * g k ^ 2) := fun g => by
      rw [sq, Finset.sum_mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div]
    simp_rw [hsq]
    rw [integral_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => integrable_quad_term lam w hlam i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => integrable_quad_term lam w hlam i j]
    rw [Finset.sum_eq_single i]
    · congr 1; funext g; ring
    · intro j _ hji
      exact integral_cross_term_eq_zero lam w hji.symm
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hexpand, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : lam i * w i ^ 2 = ∫ _ : Fin n → ℝ, lam i * w i ^ 2 ∂gaussPi n := by
    simp
  have h2 : Integrable (fun g : Fin n → ℝ =>
      (lam i * w i * g i) ^ 2 / (1 + ∑ k : Fin n, lam k * g k ^ 2)) (gaussPi n) := by
    simpa only [sq] using integrable_quad_term lam w hlam i i
  rw [h1, ← integral_sub (integrable_const _) h2, ← integral_const_mul]
  congr 1
  funext g
  have hD : 0 < 1 + ∑ k : Fin n, lam k * g k ^ 2 := by
    have hsum : 0 ≤ ∑ k : Fin n, lam k * g k ^ 2 :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hlam k).le (sq_nonneg _)
    linarith
  have hsplit : ∑ k : Fin n, lam k * g k ^ 2 =
      lam i * g i ^ 2 + ∑ k ∈ Finset.univ.erase i, lam k * g k ^ 2 :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  field_simp [hD.ne']
  rw [hsplit]
  ring

/-! ### 3. One-dimensional Gaussian identities and the key rational inequality -/

/-- `E[Z^2 - 1] = 0` for `Z ~ N(0, 1)`. -/
private lemma integral_sq_sub_one_gaussianReal :
    (∫ z : ℝ, (z ^ 2 - 1) ∂gaussianReal 0 1) = 0 := by
  have hvar : Var[id; gaussianReal 0 1] = 1 := by
    simp [variance_id_gaussianReal]
  have hmean : (∫ z : ℝ, z ∂gaussianReal 0 1) = 0 := by
    simp [integral_id_gaussianReal]
  have hmem : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := by
    simpa using (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal)) 2)
  have hveq := variance_eq_integral hmem.aemeasurable
  simp only [id_eq, hmean, sub_zero] at hveq
  have hsq_int : (∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1) = 1 := by linarith
  have hsq_integrable : Integrable (fun z : ℝ => z ^ 2) (gaussianReal 0 1) :=
    hmem.integrable_sq
  rw [integral_sub hsq_integrable (integrable_const 1), hsq_int]
  simp

/-- Integration-by-parts identity via FTC: `E[(1 - Z^2) / (1 + Z^2)^2] ≥ 0` for `Z ~ N(0, 1)`. -/
private lemma integral_one_sub_sq_div_sq_nonneg :
    0 ≤ ∫ z : ℝ, (1 - z ^ 2) / (1 + z ^ 2) ^ 2 ∂gaussianReal 0 1 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
  have hfac :
      (∫ x : ℝ, (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * ((1 - x ^ 2) / (1 + x ^ 2) ^ 2)) =
        (√(2 * Real.pi))⁻¹ *
          ∫ x : ℝ, (1 - x ^ 2) / (1 + x ^ 2) ^ 2 * Real.exp (-x ^ 2 / 2) := by
    rw [← integral_const_mul]
    congr 1; funext x; ring
  rw [hfac]
  refine mul_nonneg (by positivity) ?_
  let F : ℝ → ℝ := fun x => x / (1 + x ^ 2) * Real.exp (-x ^ 2 / 2)
  let g1 : ℝ → ℝ := fun x => (1 - x ^ 2) / (1 + x ^ 2) ^ 2 * Real.exp (-x ^ 2 / 2)
  let g2 : ℝ → ℝ := fun x => x ^ 2 / (1 + x ^ 2) * Real.exp (-x ^ 2 / 2)
  have hexp_int : Integrable (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num)
  have hg1_int : Integrable g1 volume := by
    have hcont : Continuous g1 := by
      refine Continuous.mul (Continuous.div (by fun_prop) (by fun_prop) fun x => by positivity)
        (by fun_prop)
    refine hexp_int.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    have hden_pos : 0 < (1 + x ^ 2) ^ 2 := by positivity
    have h1 : |1 - x ^ 2| ≤ (1 + x ^ 2) ^ 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
    have h2 : |(1 - x ^ 2) / (1 + x ^ 2) ^ 2| ≤ 1 := by
      rw [abs_div, abs_of_pos hden_pos, div_le_one hden_pos]
      exact h1
    have hexp_eq : Real.exp (-x ^ 2 / 2) = Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
      congr 1; ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), hexp_eq]
    calc
      |(1 - x ^ 2) / (1 + x ^ 2) ^ 2| * Real.exp (-(1 / 2 : ℝ) * x ^ 2)
          ≤ 1 * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by gcongr
      _ = Real.exp (-(1 / 2 : ℝ) * x ^ 2) := one_mul _
  have hg2_int : Integrable g2 volume := by
    have hcont : Continuous g2 := by
      refine Continuous.mul (Continuous.div (by fun_prop) (by fun_prop) fun x => by positivity)
        (by fun_prop)
    refine hexp_int.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    have hexp_eq : Real.exp (-x ^ 2 / 2) = Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
      congr 1; ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (div_nonneg (sq_nonneg _) (by positivity)), hexp_eq]
    have hle : x ^ 2 / (1 + x ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    calc
      x ^ 2 / (1 + x ^ 2) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)
          ≤ 1 * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by gcongr
      _ = Real.exp (-(1 / 2 : ℝ) * x ^ 2) := one_mul _
  have hderiv : ∀ x : ℝ, HasDerivAt F (g1 x - g2 x) x := by
    intro x
    have hden : (1 + x ^ 2 : ℝ) ≠ 0 := by positivity
    have hq : HasDerivAt (fun t : ℝ => t / (1 + t ^ 2))
        ((1 * (1 + x ^ 2) - x * (2 * x)) / (1 + x ^ 2) ^ 2) x := by
      have hd : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x).const_add 1
      exact (hasDerivAt_id x).div hd hden
    have he : HasDerivAt (fun t : ℝ => Real.exp (-t ^ 2 / 2))
        (Real.exp (-x ^ 2 / 2) * (-x)) x := by
      have h1 : HasDerivAt (fun t : ℝ => -t ^ 2) (-(2 * x)) x := by
        have h2 := (hasDerivAt_pow 2 x).neg
        have h3 : (-(↑(2 : ℕ) * x ^ (2 - 1) : ℝ)) = -(2 * x) := by norm_num
        rw [h3] at h2
        exact h2
      have harg : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-x) x := by
        have h2 := h1.div_const 2
        have hval : -(2 * x) / 2 = -x := by ring
        rwa [hval] at h2
      exact harg.exp
    have hprod := hq.mul he
    have hval :
        (1 * (1 + x ^ 2) - x * (2 * x)) / (1 + x ^ 2) ^ 2 * Real.exp (-x ^ 2 / 2) +
          x / (1 + x ^ 2) * (Real.exp (-x ^ 2 / 2) * (-x)) = g1 x - g2 x := by
      dsimp only [g1, g2]
      field_simp [hden]
      ring
    rwa [hval] at hprod
  have hF_bound : ∀ x : ℝ, ‖F x‖ ≤ Real.exp (-x ^ 2 / 2) := fun x => by
    have hden_pos : 0 < 1 + x ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_div,
      abs_of_pos hden_pos]
    have hle : |x| / (1 + x ^ 2) ≤ 1 := by
      rw [div_le_one hden_pos]
      nlinarith [sq_nonneg (|x| - 1), sq_abs x]
    calc
      |x| / (1 + x ^ 2) * Real.exp (-x ^ 2 / 2) ≤ 1 * Real.exp (-x ^ 2 / 2) := by gcongr
      _ = Real.exp (-x ^ 2 / 2) := one_mul _
  have htend_top : Tendsto F atTop (𝓝 0) := by
    refine squeeze_zero_norm hF_bound ?_
    have hsq : Tendsto (fun x : ℝ => -x ^ 2 / 2) atTop atBot := by
      have h1 : Tendsto (fun x : ℝ => x ^ 2) atTop atTop :=
        tendsto_pow_atTop (by norm_num)
      have h2 : Tendsto (fun x : ℝ => -(x ^ 2)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp h1
      exact h2.atBot_div_const (by norm_num)
    exact Real.tendsto_exp_atBot.comp hsq
  have htend_bot : Tendsto F atBot (𝓝 0) := by
    refine squeeze_zero_norm hF_bound ?_
    have hsq : Tendsto (fun x : ℝ => -x ^ 2 / 2) atBot atBot := by
      have h1 : Tendsto (fun x : ℝ => x ^ 2) atBot atTop := by
        have hpos : Tendsto (fun x : ℝ => (-x) ^ 2) atBot atTop :=
          (tendsto_pow_atTop (by norm_num)).comp tendsto_neg_atBot_atTop
        simpa [neg_sq] using hpos
      have h2 : Tendsto (fun x : ℝ => -(x ^ 2)) atBot atBot :=
        tendsto_neg_atTop_atBot.comp h1
      exact h2.atBot_div_const (by norm_num)
    exact Real.tendsto_exp_atBot.comp hsq
  have hftc : (∫ x : ℝ, (g1 x - g2 x)) = 0 := by
    simpa using integral_of_hasDerivAt_of_tendsto hderiv (hg1_int.sub hg2_int) htend_bot htend_top
  rw [integral_sub hg1_int hg2_int] at hftc
  have hg2_nonneg : 0 ≤ ∫ x : ℝ, g2 x :=
    integral_nonneg fun x => by dsimp only [g2]; positivity
  linarith

/-- Pointwise comparison + Lemma above: for `0 < lam ≤ 1`,
`E[lam * (2 - lam) / (2 - lam + lam * Z^2)] ≤ E[1 / (1 + Z^2)]`. -/
private lemma integral_jensen_le_target {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    (∫ z : ℝ, lam * (2 - lam) / (2 - lam + lam * z ^ 2) ∂gaussianReal 0 1) ≤
      ∫ z : ℝ, 1 / (1 + z ^ 2) ∂gaussianReal 0 1 := by
  have h2m : 0 < 2 - lam := by linarith
  have h1m : 0 ≤ 1 - lam := by linarith
  have hpw : ∀ z : ℝ,
      (1 - lam) * ((1 - z ^ 2) / (1 + z ^ 2) ^ 2) ≤
        1 / (1 + z ^ 2) - lam * (2 - lam) / (2 - lam + lam * z ^ 2) := by
    intro z
    have hden1 : 0 < 1 + z ^ 2 := by positivity
    have hden2 : 0 < 2 - lam + lam * z ^ 2 := by positivity
    rw [← sub_nonneg]
    have hdiff :
        1 / (1 + z ^ 2) - lam * (2 - lam) / (2 - lam + lam * z ^ 2) -
          (1 - lam) * ((1 - z ^ 2) / (1 + z ^ 2) ^ 2) =
        2 * (1 - lam) ^ 2 * 2 * z ^ 2 / ((1 + z ^ 2) ^ 2 * (2 - lam + lam * z ^ 2)) := by
      field_simp [hden1.ne', hden2.ne']
      ring
    rw [hdiff]
    positivity
  have hcont_lhs : Continuous (fun z : ℝ => (1 - lam) * ((1 - z ^ 2) / (1 + z ^ 2) ^ 2)) :=
    continuous_const.mul (Continuous.div (by fun_prop) (by fun_prop) fun z => by positivity)
  have hint_lhs : Integrable (fun z : ℝ => (1 - lam) * ((1 - z ^ 2) / (1 + z ^ 2) ^ 2))
      (gaussianReal 0 1) := by
    refine Integrable.of_bound hcont_lhs.aestronglyMeasurable (1 - lam)
      (Eventually.of_forall fun z => ?_)
    have hden_pos : 0 < (1 + z ^ 2) ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1m, abs_div, abs_of_pos hden_pos]
    have h1 : |1 - z ^ 2| / (1 + z ^ 2) ^ 2 ≤ 1 := by
      rw [div_le_one hden_pos, abs_le]
      constructor <;> nlinarith [sq_nonneg z, sq_nonneg (z ^ 2)]
    nlinarith
  have hcont_t : Continuous (fun z : ℝ => 1 / (1 + z ^ 2)) :=
    Continuous.div continuous_const (by fun_prop) fun z => by positivity
  have hint_t : Integrable (fun z : ℝ => 1 / (1 + z ^ 2)) (gaussianReal 0 1) := by
    refine Integrable.of_bound hcont_t.aestronglyMeasurable 1 (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact (div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg z])
  have hcont_j : Continuous (fun z : ℝ => lam * (2 - lam) / (2 - lam + lam * z ^ 2)) :=
    Continuous.div continuous_const (by fun_prop) fun z => by positivity
  have hint_j : Integrable (fun z : ℝ => lam * (2 - lam) / (2 - lam + lam * z ^ 2))
      (gaussianReal 0 1) := by
    refine Integrable.of_bound hcont_j.aestronglyMeasurable lam (Eventually.of_forall fun z => ?_)
    have hden : 0 < 2 - lam + lam * z ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), div_le_iff₀ hden]
    have hterm : 0 ≤ lam * (lam * z ^ 2) := mul_nonneg hlam0.le (mul_nonneg hlam0.le (sq_nonneg z))
    linarith
  have hint_sub : Integrable (fun z : ℝ =>
      1 / (1 + z ^ 2) - lam * (2 - lam) / (2 - lam + lam * z ^ 2)) (gaussianReal 0 1) :=
    hint_t.sub hint_j
  have hint_le := integral_mono hint_lhs hint_sub hpw
  rw [integral_const_mul, integral_sub hint_t hint_j] at hint_le
  have hnonneg : 0 ≤ (1 - lam) * ∫ z : ℝ, (1 - z ^ 2) / (1 + z ^ 2) ^ 2 ∂gaussianReal 0 1 :=
    mul_nonneg h1m integral_one_sub_sq_div_sq_nonneg
  linarith

/-! ### 4. Tangent-line inequality and upper bound on `objective u X` -/

/-- For each coordinate `i`, the `i`-th integral in `diagObjective` is at most
`∫ z, 1 / (1 + z^2) ∂gaussianReal 0 1`. -/
private lemma integral_coord_le_target {n : ℕ} (lam : Fin n → ℝ)
    (hlam : ∀ k, 0 < lam k) (hsum : ∑ k : Fin n, lam k = 1) (i : Fin n) :
    (∫ g : Fin n → ℝ,
      lam i * (1 + ∑ k ∈ Finset.univ.erase i, lam k * g k ^ 2) /
        (1 + ∑ k : Fin n, lam k * g k ^ 2) ∂gaussPi n) ≤
      ∫ z : ℝ, 1 / (1 + z ^ 2) ∂gaussianReal 0 1 := by
  have hlam_le : lam i ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun k _ => (hlam k).le) (Finset.mem_univ i)
  have h2m : 0 < 2 - lam i := by linarith
  have hli_pos : 0 < lam i := hlam i
  let ψ : ℝ → ℝ := fun z => lam i * (2 - lam i) / (2 - lam i + lam i * z ^ 2)
  let φ : ℝ → ℝ := fun z => lam i ^ 2 * z ^ 2 / (2 - lam i + lam i * z ^ 2) ^ 2
  have hR_sum : ∑ k ∈ Finset.univ.erase i, lam k = 1 - lam i := by
    have := Finset.add_sum_erase Finset.univ lam (Finset.mem_univ i)
    linarith
  have hpw : ∀ g : Fin n → ℝ,
      lam i * (1 + ∑ k ∈ Finset.univ.erase i, lam k * g k ^ 2) /
        (1 + ∑ k : Fin n, lam k * g k ^ 2) ≤
      ψ (g i) + ∑ k ∈ Finset.univ.erase i, lam k * (φ (g i) * (g k ^ 2 - 1)) := by
    intro g
    set r : ℝ := ∑ k ∈ Finset.univ.erase i, lam k * g k ^ 2
    set r₀ : ℝ := 1 - lam i
    set A : ℝ := lam i * g i ^ 2
    have hA : 0 ≤ A := mul_nonneg hli_pos.le (sq_nonneg _)
    have hr : 0 ≤ r := Finset.sum_nonneg fun k _ => mul_nonneg (hlam k).le (sq_nonneg _)
    have hden1 : 0 < 1 + A + r := by linarith
    have hden2 : 0 < 2 - lam i + A := by linarith
    have htot : 1 + ∑ k : Fin n, lam k * g k ^ 2 = 1 + A + r := by
      rw [← Finset.add_sum_erase Finset.univ (fun k => lam k * g k ^ 2) (Finset.mem_univ i)]
      ring
    have hlin : ∑ k ∈ Finset.univ.erase i, lam k * (φ (g i) * (g k ^ 2 - 1)) =
        φ (g i) * (r - r₀) := by
      have : ∀ k ∈ Finset.univ.erase i,
          lam k * (φ (g i) * (g k ^ 2 - 1)) = φ (g i) * (lam k * g k ^ 2 - lam k) := by
        intro k _; ring
      rw [Finset.sum_congr rfl this, ← Finset.mul_sum, Finset.sum_sub_distrib, hR_sum]
    rw [htot, hlin]
    dsimp only [ψ, φ]
    rw [← sub_nonneg]
    have hident :
        lam i * (2 - lam i) / (2 - lam i + A) +
          lam i ^ 2 * g i ^ 2 / (2 - lam i + A) ^ 2 * (r - r₀) -
          lam i * (1 + r) / (1 + A + r) =
        lam i * A * (r - r₀) ^ 2 / ((1 + A + r) * (2 - lam i + A) ^ 2) := by
      have hAdef : lam i ^ 2 * g i ^ 2 = lam i * A := by simp only [A]; ring
      rw [hAdef]
      field_simp [hden1.ne', hden2.ne']
      simp only [r₀]
      ring
    rw [hident]
    exact div_nonneg (mul_nonneg (mul_nonneg hli_pos.le hA) (sq_nonneg _)) (by positivity)
  have hint_lhs : Integrable (fun g : Fin n → ℝ =>
      lam i * (1 + ∑ k ∈ Finset.univ.erase i, lam k * g k ^ 2) /
        (1 + ∑ k : Fin n, lam k * g k ^ 2)) (gaussPi n) := by
    have hcont : Continuous (fun g : Fin n → ℝ =>
        lam i * (1 + ∑ k ∈ Finset.univ.erase i, lam k * g k ^ 2) /
          (1 + ∑ k : Fin n, lam k * g k ^ 2)) := by
      refine Continuous.div ?_ ?_ fun g => ?_
      · exact continuous_const.mul (continuous_const.add
          (continuous_finsetSum _ fun k _ => continuous_const.mul ((continuous_apply k).pow 2)))
      · exact continuous_const.add
          (continuous_finsetSum _ fun k _ => continuous_const.mul ((continuous_apply k).pow 2))
      · have hs : 0 ≤ ∑ k : Fin n, lam k * g k ^ 2 :=
          Finset.sum_nonneg fun k _ => mul_nonneg (hlam k).le (sq_nonneg _)
        linarith
    refine Integrable.of_bound hcont.aestronglyMeasurable (lam i) (Eventually.of_forall fun g => ?_)
    have hs1 : 0 ≤ ∑ k ∈ Finset.univ.erase i, lam k * g k ^ 2 :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hlam k).le (sq_nonneg _)
    have hs2 : ∑ k : Fin n, lam k * g k ^ 2 =
        lam i * g i ^ 2 + ∑ k ∈ Finset.univ.erase i, lam k * g k ^ 2 :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    have hA : 0 ≤ lam i * g i ^ 2 := mul_nonneg hli_pos.le (sq_nonneg (g i))
    have hD : 0 < 1 + ∑ k : Fin n, lam k * g k ^ 2 := by rw [hs2]; linarith
    have hnum_nn : 0 ≤ lam i * (1 + ∑ k ∈ Finset.univ.erase i, lam k * g k ^ 2) :=
      mul_nonneg hli_pos.le (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnum_nn hD.le), div_le_iff₀ hD, hs2]
    have hliA : 0 ≤ lam i * (lam i * g i ^ 2) := mul_nonneg hli_pos.le hA
    linarith
  have hden_pos : ∀ z : ℝ, 0 < 2 - lam i + lam i * z ^ 2 := fun z => by
    have : 0 ≤ lam i * z ^ 2 := mul_nonneg hli_pos.le (sq_nonneg z)
    linarith
  have hψ_cont : Continuous ψ :=
    Continuous.div continuous_const (by fun_prop) fun z => (hden_pos z).ne'
  have hφ_cont : Continuous φ :=
    Continuous.div (by fun_prop) (by fun_prop) fun z => (pow_pos (hden_pos z) 2).ne'
  have hint_ψ : Integrable (fun g : Fin n → ℝ => ψ (g i)) (gaussPi n) := by
    refine Integrable.of_bound (hψ_cont.comp (continuous_apply i)).aestronglyMeasurable (lam i)
      (Eventually.of_forall fun g => ?_)
    dsimp only [ψ]
    have hden := hden_pos (g i)
    have hnum_pos : 0 < lam i * (2 - lam i) := mul_pos hli_pos h2m
    rw [Real.norm_eq_abs, abs_of_pos (div_pos hnum_pos hden), div_le_iff₀ hden]
    have hterm : 0 ≤ lam i * (lam i * g i ^ 2) :=
      mul_nonneg hli_pos.le (mul_nonneg hli_pos.le (sq_nonneg (g i)))
    linarith
  have hφ_bound : ∀ z : ℝ, ‖φ z‖ ≤ lam i / (2 - lam i) := fun z => by
    dsimp only [φ]
    have hden2 : 0 < (2 - lam i + lam i * z ^ 2) ^ 2 := pow_pos (hden_pos z) 2
    have hnum_nn : 0 ≤ lam i ^ 2 * z ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnum_nn hden2.le), div_le_div_iff₀ hden2 h2m]
    have hA : 0 ≤ lam i * z ^ 2 := mul_nonneg hli_pos.le (sq_nonneg z)
    have hsq1 : 0 ≤ (2 - lam i) ^ 2 + (lam i * z ^ 2) ^ 2 := by positivity
    have hexp : lam i * (2 - lam i + lam i * z ^ 2) ^ 2 - lam i ^ 2 * z ^ 2 * (2 - lam i) =
        lam i * ((2 - lam i) ^ 2 + (2 - lam i) * (lam i * z ^ 2) + (lam i * z ^ 2) ^ 2) := by
      ring
    have hrhs_nn : 0 ≤ lam i * ((2 - lam i) ^ 2 + (2 - lam i) * (lam i * z ^ 2) +
        (lam i * z ^ 2) ^ 2) :=
      mul_nonneg hli_pos.le (by nlinarith [mul_nonneg h2m.le hA])
    linarith
  have hint_sq_k : ∀ k : Fin n, Integrable (fun g : Fin n → ℝ => g k ^ 2 - 1) (gaussPi n) := by
    intro k
    have hmem : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := by
      simpa using (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal)) 2)
    have h1 : Integrable (fun x : ℝ => x ^ 2 - 1) (gaussianReal 0 1) :=
      hmem.integrable_sq.sub (integrable_const 1)
    exact (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) k).integrable_comp_of_integrable h1
  have hint_term : ∀ k : Fin n,
      Integrable (fun g : Fin n → ℝ => lam k * (φ (g i) * (g k ^ 2 - 1))) (gaussPi n) := by
    intro k
    refine Integrable.const_mul ?_ (lam k)
    exact (hint_sq_k k).bdd_mul (hφ_cont.comp (continuous_apply i)).aestronglyMeasurable
      (Eventually.of_forall fun g => hφ_bound (g i))
  have hint_rhs : Integrable (fun g : Fin n → ℝ =>
      ψ (g i) + ∑ k ∈ Finset.univ.erase i, lam k * (φ (g i) * (g k ^ 2 - 1))) (gaussPi n) :=
    hint_ψ.add (integrable_finsetSum _ fun k _ => hint_term k)
  have hindep : iIndepFun (fun (k : Fin n) (g : Fin n → ℝ) => g k) (gaussPi n) :=
    iIndepFun_pi fun _ => aemeasurable_id
  have hterm_zero : ∀ k ∈ Finset.univ.erase i,
      (∫ g : Fin n → ℝ, lam k * (φ (g i) * (g k ^ 2 - 1)) ∂gaussPi n) = 0 := by
    intro k hk
    have hik : i ≠ k := (Finset.ne_of_mem_erase hk).symm
    rw [integral_const_mul]
    have hind_ik : (fun g : Fin n → ℝ => φ (g i)) ⟂ᵢ[gaussPi n]
        (fun g : Fin n → ℝ => g k ^ 2 - 1) :=
      (hindep.indepFun hik).comp hφ_cont.measurable
        ((continuous_pow 2).sub continuous_const).measurable
    rw [hind_ik.integral_fun_mul_eq_mul_integral
      (hφ_cont.comp (continuous_apply i)).aestronglyMeasurable
      (((continuous_apply k).pow 2).sub continuous_const).aestronglyMeasurable]
    have hk0 : (∫ g : Fin n → ℝ, (g k ^ 2 - 1) ∂gaussPi n) = 0 := by
      rw [integral_eval_gaussPi k (fun z : ℝ => z ^ 2 - 1)
        ((continuous_pow 2).sub continuous_const).aestronglyMeasurable,
        integral_sq_sub_one_gaussianReal]
    rw [hk0, mul_zero, mul_zero]
  have hle := integral_mono hint_lhs hint_rhs hpw
  rw [integral_add hint_ψ (integrable_finsetSum _ fun k _ => hint_term k),
    integral_finsetSum _ fun k _ => hint_term k,
    Finset.sum_eq_zero hterm_zero, add_zero] at hle
  rw [integral_eval_gaussPi i ψ hψ_cont.aestronglyMeasurable] at hle
  exact hle.trans (integral_jensen_le_target hli_pos hlam_le)

/-- Global upper bound: for every unit `u` and positive definite trace-1 matrix `X`,
`objective u X ≤ ∫ z, 1 / (1 + z^2) ∂gaussianReal 0 1`. -/
private lemma objective_le_target {n : ℕ} (u : Fin n → ℝ) (hu : u ⬝ᵥ u = 1)
    (X : Matrix (Fin n) (Fin n) ℝ) (hX : X.PosDef) (htr : X.trace = 1) :
    OMA.S_mo_481920.objective u X ≤ ∫ z : ℝ, 1 / (1 + z ^ 2) ∂gaussianReal 0 1 := by
  have hH : X.IsHermitian := hX.isHermitian
  let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let lam : Fin n → ℝ := hH.eigenvalues
  have hU_mem : U ∈ unitaryGroup (Fin n) ℝ := hH.eigenvectorUnitary.prop
  have hU_mul : U * Uᵀ = 1 := by
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (mem_unitaryGroup_iff.mp hU_mem)
  have hU : Uᵀ * U = 1 := mul_eq_one_comm.mp hU_mul
  have hspec : X = U * diagonal lam * Uᵀ := by
    have hs := hH.spectral_theorem
    simpa [U, lam, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hs
  have hlam_pos : ∀ k, 0 < lam k := fun k => hX.eigenvalues_pos k
  have hlam_sum : ∑ k : Fin n, lam k = 1 := by
    have ht := hH.trace_eq_sum_eigenvalues
    simpa [lam, htr] using ht.symm
  rw [objective_eq_diagObjective u X U lam hU hspec, diagObjective_eq_sum lam (Uᵀ *ᵥ u) hlam_pos]
  have hw_sum : ∑ i : Fin n, (Uᵀ *ᵥ u) i ^ 2 = 1 := by
    have hd : (Uᵀ *ᵥ u) ⬝ᵥ (Uᵀ *ᵥ u) = u ⬝ᵥ u := by
      have hUt : Uᵀᵀ * Uᵀ = 1 := by simpa using hU_mul
      exact dotProduct_mulVec_orth hUt u u
    simpa [dotProduct, sq] using hd.trans hu
  calc
    (∑ i : Fin n, (Uᵀ *ᵥ u) i ^ 2 *
      ∫ g : Fin n → ℝ,
        lam i * (1 + ∑ k ∈ Finset.univ.erase i, lam k * g k ^ 2) /
          (1 + ∑ k : Fin n, lam k * g k ^ 2) ∂gaussPi n)
        ≤ ∑ i : Fin n, (Uᵀ *ᵥ u) i ^ 2 * ∫ z : ℝ, 1 / (1 + z ^ 2) ∂gaussianReal 0 1 := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul_of_nonneg_left (integral_coord_le_target lam hlam_pos hlam_sum i)
            (sq_nonneg _)
    _ = (∑ i : Fin n, (Uᵀ *ᵥ u) i ^ 2) * ∫ z : ℝ, 1 / (1 + z ^ 2) ∂gaussianReal 0 1 := by
          rw [← Finset.sum_mul]
    _ = ∫ z : ℝ, 1 / (1 + z ^ 2) ∂gaussianReal 0 1 := by rw [hw_sum, one_mul]

/-! ### 5. Householder orthogonal matrix and tightness of the supremum -/

/-- For any unit vector `u : Fin n → ℝ` with `n > 0`, there is an orthogonal matrix `Q`
satisfying `Qᵀ * Q = 1` and `Qᵀ *ᵥ u = Pi.single 0 1`. -/
private lemma exists_orth_mapping_unit {n : ℕ} (hn : 0 < n) (u : Fin n → ℝ) (hu : u ⬝ᵥ u = 1) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ, Qᵀ * Q = 1 ∧ Qᵀ *ᵥ u = Pi.single ⟨0, hn⟩ (1 : ℝ) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let e₀ : Fin n → ℝ := Pi.single i₀ (1 : ℝ)
  have he₀ : e₀ ⬝ᵥ e₀ = 1 := by
    simp only [dotProduct, e₀]
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro hi; exact absurd (Finset.mem_univ i₀) hi
  by_cases hue : u = e₀
  · refine ⟨1, by simp, ?_⟩
    rw [hue, transpose_one, one_mulVec]
  · let v : Fin n → ℝ := u - e₀
    have hv_pos : 0 < v ⬝ᵥ v := by
      have hne : ∃ i, v i ≠ 0 := by
        by_contra h
        push Not at h
        apply hue
        funext i
        have := h i
        simp only [v, Pi.sub_apply, sub_eq_zero] at this
        exact this
      rcases hne with ⟨i, hi⟩
      have hle : v i * v i ≤ ∑ j : Fin n, v j * v j :=
        Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)
      have hpos : 0 < v i * v i := mul_self_pos.mpr hi
      exact lt_of_lt_of_le hpos hle
    let c : ℝ := 2 / (v ⬝ᵥ v)
    let Q : Matrix (Fin n) (Fin n) ℝ := 1 - c • Matrix.vecMulVec v v
    have hQ_symm : Qᵀ = Q := by
      ext i j
      simp only [Q, transpose_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.vecMulVec_apply, one_apply, eq_comm]
      ring
    have hQ_mul : Q * Q = 1 := by
      have hvv : Matrix.vecMulVec v v * Matrix.vecMulVec v v = (v ⬝ᵥ v) • Matrix.vecMulVec v v := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
          dotProduct]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      calc
        Q * Q = (1 - c • Matrix.vecMulVec v v) * (1 - c • Matrix.vecMulVec v v) := rfl
        _ = 1 - (2 * c) • Matrix.vecMulVec v v +
              (c * c) • (Matrix.vecMulVec v v * Matrix.vecMulVec v v) := by
            noncomm_ring
            simp [two_mul, add_smul, smul_smul]
            abel
        _ = 1 - (2 * c) • Matrix.vecMulVec v v +
              (c * c * (v ⬝ᵥ v)) • Matrix.vecMulVec v v := by
            rw [hvv, smul_smul]
        _ = 1 := by
            have hc : c * c * (v ⬝ᵥ v) = 2 * c := by
              simp only [c]
              field_simp [hv_pos.ne']
            rw [hc, sub_add_cancel]
    have hvu : 2 * (v ⬝ᵥ u) = v ⬝ᵥ v := by
      have h1 : v ⬝ᵥ u = u ⬝ᵥ u - e₀ ⬝ᵥ u := by simp [v, sub_dotProduct]
      have h2 : v ⬝ᵥ v = u ⬝ᵥ u - 2 * (e₀ ⬝ᵥ u) + e₀ ⬝ᵥ e₀ := by
        simp only [v, sub_dotProduct, dotProduct_sub]
        have hcomm : u ⬝ᵥ e₀ = e₀ ⬝ᵥ u := dotProduct_comm u e₀
        linarith
      linarith
    have hQu : Q *ᵥ u = e₀ := by
      funext i
      simp only [Q, sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hvmv : (Matrix.vecMulVec v v *ᵥ u) i = v i * (v ⬝ᵥ u) := by
        simp only [mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hvmv]
      have hcu : c * (v i * (v ⬝ᵥ u)) = v i := by
        simp only [c]
        have : 2 / (v ⬝ᵥ v) * (v i * (v ⬝ᵥ u)) = v i * (2 * (v ⬝ᵥ u) / (v ⬝ᵥ v)) := by ring
        rw [this, hvu, div_self hv_pos.ne', mul_one]
      rw [hcu]
      simp [v]
    refine ⟨Q, ?_, ?_⟩
    · rw [hQ_symm]; exact hQ_mul
    · rw [hQ_symm]; exact hQu

/-- The target integral `∫ z, 1 / (1 + z^2) ∂gaussianReal 0 1` is strictly positive. -/
private lemma target_pos : 0 < ∫ z : ℝ, 1 / (1 + z ^ 2) ∂gaussianReal 0 1 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
  have hf_int : Integrable (fun x : ℝ =>
      (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * (1 / (1 + x ^ 2))) volume := by
    have hexp : Integrable (fun x : ℝ => (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2))
        volume := (integrable_exp_neg_mul_sq (by norm_num)).const_mul _
    have hcont : Continuous (fun x : ℝ =>
        (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * (1 / (1 + x ^ 2))) := by
      refine Continuous.mul (by fun_prop) (Continuous.div continuous_const (by fun_prop)
        fun x => by positivity)
    refine hexp.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    have hexp_eq : Real.exp (-x ^ 2 / 2) = Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
      congr 1; ring
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), hexp_eq]
    have hle : 1 / (1 + x ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg x])
    calc
      (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2) * (1 / (1 + x ^ 2))
          ≤ (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2) * 1 := by gcongr
      _ = (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := mul_one _
  have hsub : (∫ x in Set.Icc (0 : ℝ) 1,
        (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * (1 / (1 + x ^ 2))) ≤
      ∫ x : ℝ, (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * (1 / (1 + x ^ 2)) :=
    setIntegral_le_integral hf_int (Eventually.of_forall fun x => by positivity)
  have hconst : (∫ _ in Set.Icc (0 : ℝ) 1, ((√(2 * Real.pi))⁻¹ * Real.exp (-1) * (1 / 2))) ≤
      ∫ x in Set.Icc (0 : ℝ) 1,
        (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * (1 / (1 + x ^ 2)) := by
    refine setIntegral_mono_on (integrableOn_const (by simp)) hf_int.integrableOn
      measurableSet_Icc fun x hx => ?_
    have hx0 : 0 ≤ x := hx.1
    have hx1 : x ≤ 1 := hx.2
    have hsq : x ^ 2 ≤ 1 := by nlinarith
    have he : Real.exp (-1) ≤ Real.exp (-x ^ 2 / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    have hd : (1 / 2 : ℝ) ≤ 1 / (1 + x ^ 2) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    have h1 : (√(2 * Real.pi))⁻¹ * Real.exp (-1) ≤ (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    exact mul_le_mul h1 hd (by norm_num) (by positivity)
  have hpos_const : 0 < ∫ _ in Set.Icc (0 : ℝ) 1, ((√(2 * Real.pi))⁻¹ * Real.exp (-1) * (1 / 2)) := by
    rw [setIntegral_const]
    simp only [Measure.real, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one,
      one_smul]
    positivity
  linarith

/-- Lower bound witness: for every unit `u : Fin n → ℝ` and `0 < ε < 1`, there exists
a positive definite trace-1 matrix `X` with `objective u X ≥ (1 - ε) * target`. -/
private lemma exists_objective_ge {n : ℕ} (u : Fin n → ℝ) (hu : u ⬝ᵥ u = 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ X : Matrix (Fin n) (Fin n) ℝ, X.PosDef ∧ X.trace = 1 ∧
      (1 - ε) * (∫ z : ℝ, 1 / (1 + z ^ 2) ∂gaussianReal 0 1) ≤ OMA.S_mo_481920.objective u X := by
  have hn : 0 < n := by
    by_contra h
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h
    subst hn0
    simp [dotProduct] at hu
  rcases exists_orth_mapping_unit hn u hu with ⟨Q, hQ, hQu⟩
  let i₀ : Fin n := ⟨0, hn⟩
  have hcont_t : Continuous (fun z : ℝ => 1 / (1 + z ^ 2)) :=
    Continuous.div continuous_const (by fun_prop) fun z => by positivity
  by_cases hn1 : n = 1
  · subst hn1
    refine ⟨1, Matrix.PosDef.one, by simp, ?_⟩
    have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ) = Q * diagonal (fun _ => (1 : ℝ)) * Qᵀ := by
      simp [mul_transpose_eq_one_of_orth hQ]
    rw [objective_eq_diagObjective u 1 Q (fun _ => (1 : ℝ)) hQ h1,
      diagObjective_eq_sum (fun _ => (1 : ℝ)) (Qᵀ *ᵥ u) (fun _ => zero_lt_one)]
    rw [hQu]
    have hsimp :
        (∑ i : Fin 1, (Pi.single i₀ (1 : ℝ) i) ^ 2 *
          ∫ g : Fin 1 → ℝ,
            1 * (1 + ∑ k ∈ Finset.univ.erase i, 1 * g k ^ 2) /
              (1 + ∑ k : Fin 1, 1 * g k ^ 2) ∂gaussPi 1) =
        ∫ z : ℝ, 1 / (1 + z ^ 2) ∂gaussianReal 0 1 := by
      rw [Fin.sum_univ_one]
      have hi0 : (0 : Fin 1) = i₀ := Subsingleton.elim _ _
      rw [hi0, Pi.single_eq_same, one_pow, one_mul]
      have herase : Finset.univ.erase i₀ = ∅ := by
        ext k; simp [Subsingleton.elim k i₀]
      simp only [herase, Finset.sum_empty, add_zero, mul_one, Fin.sum_univ_one, hi0, one_mul]
      exact integral_eval_gaussPi i₀ (fun z : ℝ => 1 / (1 + z ^ 2)) hcont_t.aestronglyMeasurable
    rw [hsimp]
    nlinarith [target_pos]
  · have hn2 : 2 ≤ n := by omega
    have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn2
      linarith
    let d : Fin n → ℝ := fun i => if i = i₀ then 1 - ε else ε / ((n : ℝ) - 1)
    have hd_pos : ∀ i, 0 < d i := fun i => by
      dsimp only [d]
      split_ifs
      · linarith
      · positivity
    let X : Matrix (Fin n) (Fin n) ℝ := Q * diagonal d * Qᵀ
    have hX_pd : X.PosDef := by
      have hdiag : (diagonal d).PosDef := posDef_diagonal_iff.mpr hd_pos
      have hinj : Function.Injective (fun v : Fin n → ℝ => v ᵥ* Q) := by
        intro v₁ v₂ hv
        have := congrArg (fun w => w ᵥ* Qᵀ) hv
        simp only [vecMul_vecMul, mul_transpose_eq_one_of_orth hQ, vecMul_one] at this
        exact this
      simpa [X, conjTranspose_eq_transpose_of_trivial] using
        hdiag.mul_mul_conjTranspose_same hinj
    have hX_tr : X.trace = 1 := by
      calc
        X.trace = (Q * diagonal d * Qᵀ).trace := rfl
        _ = (Qᵀ * Q * diagonal d).trace := by
          rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
        _ = (diagonal d).trace := by rw [hQ, Matrix.one_mul]
        _ = ∑ i : Fin n, d i := Matrix.trace_diagonal d
        _ = d i₀ + ∑ i ∈ Finset.univ.erase i₀, d i :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
        _ = (1 - ε) + ∑ _ ∈ Finset.univ.erase i₀, (ε / ((n : ℝ) - 1)) := by
          have h0 : d i₀ = 1 - ε := by simp [d]
          rw [h0]
          congr 1
          refine Finset.sum_congr rfl fun i hi => ?_
          simp [d, Finset.ne_of_mem_erase hi]
        _ = (1 - ε) + ((Finset.univ.erase i₀).card : ℝ) * (ε / ((n : ℝ) - 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ = 1 := by
          have hcard : ((Finset.univ.erase i₀).card : ℝ) = (n : ℝ) - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
              Nat.cast_sub (by omega), Nat.cast_one]
          rw [hcard]
          field_simp [hnm1_pos.ne']
          ring
    refine ⟨X, hX_pd, hX_tr, ?_⟩
    rw [objective_eq_diagObjective u X Q d hQ rfl, diagObjective_eq_sum d (Qᵀ *ᵥ u) hd_pos, hQu]
    rw [Finset.sum_eq_single i₀]
    · rw [Pi.single_eq_same, one_pow, one_mul]
      have hd0 : d i₀ = 1 - ε := by simp [d]
      have hcont_low : Continuous (fun g : Fin n → ℝ => 1 / (1 + g i₀ ^ 2)) :=
        hcont_t.comp (continuous_apply i₀)
      have hint_low : Integrable (fun g : Fin n → ℝ => (1 - ε) * (1 / (1 + g i₀ ^ 2)))
          (gaussPi n) := by
        refine Integrable.const_mul ?_ (1 - ε)
        refine Integrable.of_bound hcont_low.aestronglyMeasurable 1
          (Eventually.of_forall fun g => ?_)
        rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
        exact (div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg (g i₀)])
      have hint_hi : Integrable (fun g : Fin n → ℝ =>
          d i₀ * (1 + ∑ k ∈ Finset.univ.erase i₀, d k * g k ^ 2) /
            (1 + ∑ k : Fin n, d k * g k ^ 2)) (gaussPi n) := by
        have hcont : Continuous (fun g : Fin n → ℝ =>
            d i₀ * (1 + ∑ k ∈ Finset.univ.erase i₀, d k * g k ^ 2) /
              (1 + ∑ k : Fin n, d k * g k ^ 2)) := by
          refine Continuous.div ?_ ?_ fun g => ?_
          · exact continuous_const.mul (continuous_const.add
              (continuous_finsetSum _ fun k _ => continuous_const.mul ((continuous_apply k).pow 2)))
          · exact continuous_const.add
              (continuous_finsetSum _ fun k _ => continuous_const.mul ((continuous_apply k).pow 2))
          · have hs : 0 ≤ ∑ k : Fin n, d k * g k ^ 2 :=
              Finset.sum_nonneg fun k _ => mul_nonneg (hd_pos k).le (sq_nonneg _)
            linarith
        refine Integrable.of_bound hcont.aestronglyMeasurable (d i₀)
          (Eventually.of_forall fun g => ?_)
        have hs1 : 0 ≤ ∑ k ∈ Finset.univ.erase i₀, d k * g k ^ 2 :=
          Finset.sum_nonneg fun k _ => mul_nonneg (hd_pos k).le (sq_nonneg _)
        have hs2 : ∑ k : Fin n, d k * g k ^ 2 =
            d i₀ * g i₀ ^ 2 + ∑ k ∈ Finset.univ.erase i₀, d k * g k ^ 2 :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
        have hA : 0 ≤ d i₀ * g i₀ ^ 2 := mul_nonneg (hd_pos i₀).le (sq_nonneg (g i₀))
        have hD : 0 < 1 + ∑ k : Fin n, d k * g k ^ 2 := by rw [hs2]; linarith
        have hnum_nn : 0 ≤ d i₀ * (1 + ∑ k ∈ Finset.univ.erase i₀, d k * g k ^ 2) :=
          mul_nonneg (hd_pos i₀).le (by linarith)
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnum_nn hD.le), div_le_iff₀ hD, hs2]
        have hdiA : 0 ≤ d i₀ * (d i₀ * g i₀ ^ 2) := mul_nonneg (hd_pos i₀).le hA
        linarith
      have hpw_low : ∀ g : Fin n → ℝ,
          (1 - ε) * (1 / (1 + g i₀ ^ 2)) ≤
            d i₀ * (1 + ∑ k ∈ Finset.univ.erase i₀, d k * g k ^ 2) /
              (1 + ∑ k : Fin n, d k * g k ^ 2) := by
        intro g
        set R : ℝ := ∑ k ∈ Finset.univ.erase i₀, d k * g k ^ 2
        have hR : 0 ≤ R := Finset.sum_nonneg fun k _ => mul_nonneg (hd_pos k).le (sq_nonneg _)
        have hs2 : 1 + ∑ k : Fin n, d k * g k ^ 2 = 1 + (1 - ε) * g i₀ ^ 2 + R := by
          rw [← Finset.add_sum_erase Finset.univ (fun k => d k * g k ^ 2) (Finset.mem_univ i₀), hd0]
          ring
        rw [hd0, hs2]
        have hD1 : 0 < 1 + g i₀ ^ 2 := by positivity
        have h1m : 0 < 1 - ε := by linarith
        have hD2 : 0 < 1 + (1 - ε) * g i₀ ^ 2 + R := by
          have : 0 ≤ (1 - ε) * g i₀ ^ 2 := mul_nonneg h1m.le (sq_nonneg _)
          linarith
        rw [mul_one_div, div_le_div_iff₀ hD1 hD2]
        have hdiff : (1 - ε) * (1 + R) * (1 + g i₀ ^ 2) -
            (1 - ε) * (1 + (1 - ε) * g i₀ ^ 2 + R) =
            (1 - ε) * (ε * g i₀ ^ 2 + R * g i₀ ^ 2) := by ring
        have hdiff_nn : 0 ≤ (1 - ε) * (ε * g i₀ ^ 2 + R * g i₀ ^ 2) :=
          mul_nonneg h1m.le (add_nonneg (mul_nonneg hε0.le (sq_nonneg _))
            (mul_nonneg hR (sq_nonneg _)))
        linarith
      have hle := integral_mono hint_low hint_hi hpw_low
      rw [integral_const_mul] at hle
      rw [integral_eval_gaussPi i₀ (fun z : ℝ => 1 / (1 + z ^ 2)) hcont_t.aestronglyMeasurable]
        at hle
      exact hle
    · intro i _ hi
      have h0 : (Pi.single i₀ (1 : ℝ) : Fin n → ℝ) i = 0 :=
        Pi.single_eq_of_ne (M := fun _ => ℝ) hi 1
      rw [h0]
      simp
    · intro hi; exact absurd (Finset.mem_univ i₀) hi

/-- Main theorem proved cleanly inside namespace `MO481920`. -/
theorem main_proof :
    ∀ (n : ℕ) (u : Fin n → ℝ), u ⬝ᵥ u = 1 →
      sSup {v : ℝ | ∃ X : Matrix (Fin n) (Fin n) ℝ,
        X.PosDef ∧ X.trace = 1 ∧ v = OMA.S_mo_481920.objective u X} =
        ∫ z : ℝ, 1 / (1 + z ^ 2) ∂(gaussianReal 0 1) := by
  intro n u hu
  set S : Set ℝ := {v : ℝ | ∃ X : Matrix (Fin n) (Fin n) ℝ,
    X.PosDef ∧ X.trace = 1 ∧ v = OMA.S_mo_481920.objective u X}
  set T : ℝ := ∫ z : ℝ, 1 / (1 + z ^ 2) ∂(gaussianReal 0 1)
  have hS_ne : S.Nonempty := by
    rcases exists_objective_ge u hu (ε := 1 / 2) (by norm_num) (by norm_num) with
      ⟨X, hX, htr, _⟩
    exact ⟨OMA.S_mo_481920.objective u X, X, hX, htr, rfl⟩
  have hS_le : ∀ v ∈ S, v ≤ T := by
    rintro v ⟨X, hX, htr, rfl⟩
    exact objective_le_target u hu X hX htr
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt hS_ne hS_le fun y hy => ?_
  have hT_pos : 0 < T := target_pos
  let ε : ℝ := min (1 / 2) ((T - y) / (2 * T))
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_le : ε ≤ (T - y) / (2 * T) := min_le_right _ _
  rcases exists_objective_ge u hu hε0 hε1 with ⟨X, hX, htr, hge⟩
  refine ⟨OMA.S_mo_481920.objective u X, ⟨X, hX, htr, rfl⟩, ?_⟩
  have hεT : ε * T ≤ (T - y) / 2 := by
    have := mul_le_mul_of_nonneg_right hε_le hT_pos.le
    have hcancel : (T - y) / (2 * T) * T = (T - y) / 2 := by
      field_simp [hT_pos.ne']
    linarith
  linarith

end MO481920

theorem OMA.solution : type_of% @OMA.S_mo_481920.main :=
  MO481920.main_proof
