import OMAStatements.S_mo_304255

namespace MO304255Proof

open Filter Topology
open scoped Classical Cardinal

/-! ## Section 1: Elementary real functions `phi` and `psi` and analytic zero-set countability -/

private noncomputable def phi (u : ℝ) : ℝ := u / (1 + u)

private lemma phi_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ phi u :=
  div_nonneg hu (by linarith)

private lemma phi_pos {u : ℝ} (hu : 0 < u) : 0 < phi u :=
  div_pos hu (by linarith)

private lemma phi_lt_one {u : ℝ} (hu : 0 ≤ u) : phi u < 1 := by
  unfold phi
  rw [div_lt_one (by linarith)]
  linarith

private lemma phi_mono {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u ≤ v) :
    phi u ≤ phi v := by
  unfold phi
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma phi_strictMono {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) :
    phi u < phi v := by
  unfold phi
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma phi_add_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    phi (u + v) ≤ phi u + phi v := by
  unfold phi
  have h1 : 0 < 1 + u := by linarith
  have h2 : 0 < 1 + v := by linarith
  have h3 : 0 < 1 + (u + v) := by linarith
  have ha : u / (1 + (u + v)) ≤ u / (1 + u) := by
    rw [div_le_div_iff₀ h3 h1]
    nlinarith
  have hb : v / (1 + (u + v)) ≤ v / (1 + v) := by
    rw [div_le_div_iff₀ h3 h2]
    nlinarith
  calc
    (u + v) / (1 + (u + v)) = u / (1 + (u + v)) + v / (1 + (u + v)) := add_div _ _ _
    _ ≤ u / (1 + u) + v / (1 + v) := add_le_add ha hb

private lemma phi_subadd {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : c ≤ a + b) :
    phi c ≤ phi a + phi b :=
  (phi_mono hc (add_nonneg ha hb) h).trans (phi_add_le ha hb)

private lemma minkowski2 {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    Real.sqrt ((a₁ + a₂) ^ 2 + (b₁ + b₂) ^ 2) ≤
      Real.sqrt (a₁ ^ 2 + b₁ ^ 2) + Real.sqrt (a₂ ^ 2 + b₂ ^ 2) := by
  have hs1 : 0 ≤ Real.sqrt (a₁ ^ 2 + b₁ ^ 2) := Real.sqrt_nonneg _
  have hs2 : 0 ≤ Real.sqrt (a₂ ^ 2 + b₂ ^ 2) := Real.sqrt_nonneg _
  have hcs : a₁ * a₂ + b₁ * b₂ ≤
      Real.sqrt (a₁ ^ 2 + b₁ ^ 2) * Real.sqrt (a₂ ^ 2 + b₂ ^ 2) := by
    have hsq : (a₁ * a₂ + b₁ * b₂) ^ 2 ≤ (a₁ ^ 2 + b₁ ^ 2) * (a₂ ^ 2 + b₂ ^ 2) := by
      nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁)]
    calc
      a₁ * a₂ + b₁ * b₂ = Real.sqrt ((a₁ * a₂ + b₁ * b₂) ^ 2) :=
        (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt ((a₁ ^ 2 + b₁ ^ 2) * (a₂ ^ 2 + b₂ ^ 2)) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (a₁ ^ 2 + b₁ ^ 2) * Real.sqrt (a₂ ^ 2 + b₂ ^ 2) :=
        Real.sqrt_mul (by positivity) _
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h1 : (Real.sqrt (a₁ ^ 2 + b₁ ^ 2)) ^ 2 = a₁ ^ 2 + b₁ ^ 2 := Real.sq_sqrt (by positivity)
  have h2 : (Real.sqrt (a₂ ^ 2 + b₂ ^ 2)) ^ 2 = a₂ ^ 2 + b₂ ^ 2 := Real.sq_sqrt (by positivity)
  nlinarith

private noncomputable def psi (a t : ℝ) : ℝ := phi (Real.sqrt (a ^ 2 + t ^ 2))

private lemma psi_zero {t : ℝ} (ht : 0 < t) : psi 0 t = phi t := by
  unfold psi
  simp [Real.sqrt_sq ht.le]

private lemma analyticAt_sqrt_sq_add (a : ℝ) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    AnalyticAt ℝ (fun t : ℝ => Real.sqrt (a ^ 2 + t ^ 2)) t₀ := by
  let g : ℝ → ℝ := fun t => Real.exp ((1 / 2 : ℝ) * Real.log (a ^ 2 + t ^ 2))
  have hpos : 0 < a ^ 2 + t₀ ^ 2 := by positivity
  have hpoly : AnalyticAt ℝ (fun t : ℝ => a ^ 2 + t ^ 2) t₀ :=
    analyticAt_const.add (analyticAt_id.pow 2)
  have hlog : AnalyticAt ℝ (fun t : ℝ => Real.log (a ^ 2 + t ^ 2)) t₀ :=
    hpoly.log hpos
  have hg : AnalyticAt ℝ g t₀ :=
    (analyticAt_const.mul hlog).rexp
  have heq : g =ᶠ[𝓝 t₀] (fun t : ℝ => Real.sqrt (a ^ 2 + t ^ 2)) := by
    filter_upwards [Ioi_mem_nhds ht₀] with t ht
    have htpos : 0 < t := ht
    have hpt : 0 < a ^ 2 + t ^ 2 := by positivity
    change Real.exp ((1 / 2 : ℝ) * Real.log (a ^ 2 + t ^ 2)) = Real.sqrt (a ^ 2 + t ^ 2)
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpt, mul_comm]
  exact hg.congr heq

private lemma analyticAt_phi {t₀ : ℝ} (ht₀ : 0 < t₀) : AnalyticAt ℝ phi t₀ := by
  unfold phi
  exact analyticAt_id.div (analyticAt_const.add analyticAt_id) (by linarith)

private lemma analyticAt_psi (a : ℝ) {t₀ : ℝ} (ht₀ : 0 < t₀) : AnalyticAt ℝ (psi a) t₀ := by
  unfold psi phi
  have hs := analyticAt_sqrt_sq_add a ht₀
  have hne : 1 + Real.sqrt (a ^ 2 + t₀ ^ 2) ≠ 0 := by
    linarith [Real.sqrt_nonneg (a ^ 2 + t₀ ^ 2)]
  exact hs.div (analyticAt_const.add hs) hne

private lemma hasDerivAt_phi {t : ℝ} (ht : 0 < t) :
    HasDerivAt phi (1 / (1 + t) ^ 2) t := by
  have h1 : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
  have h2 : HasDerivAt (fun x : ℝ => 1 + x) 1 t := h1.const_add 1
  have hne : 1 + t ≠ 0 := by linarith
  have hdiv := h1.div h2 hne
  have heq : (1 * (1 + t) - t * 1) / (1 + t) ^ 2 = 1 / (1 + t) ^ 2 := by ring
  rw [heq] at hdiv
  exact hdiv

private lemma hasDerivAt_psi (a : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (psi a)
      (t / (Real.sqrt (a ^ 2 + t ^ 2) * (1 + Real.sqrt (a ^ 2 + t ^ 2)) ^ 2)) t := by
  have hsq : HasDerivAt (fun x : ℝ => a ^ 2 + x ^ 2) (2 * t) t := by
    have h1 := (hasDerivAt_pow 2 t).const_add (a ^ 2)
    have heq : (2 : ℕ) * t ^ (2 - 1) = 2 * t := by ring
    rw [heq] at h1
    exact h1
  have hpos : a ^ 2 + t ^ 2 ≠ 0 := by positivity
  have hsqrt : HasDerivAt (fun x : ℝ => Real.sqrt (a ^ 2 + x ^ 2))
      ((2 * t) / (2 * Real.sqrt (a ^ 2 + t ^ 2))) t := hsq.sqrt hpos
  have hspos : 0 < Real.sqrt (a ^ 2 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hcomp := (hasDerivAt_phi hspos).comp t hsqrt
  have heq : (1 / (1 + Real.sqrt (a ^ 2 + t ^ 2)) ^ 2) *
      ((2 * t) / (2 * Real.sqrt (a ^ 2 + t ^ 2))) =
      t / (Real.sqrt (a ^ 2 + t ^ 2) * (1 + Real.sqrt (a ^ 2 + t ^ 2)) ^ 2) := by
    field_simp [hspos.ne']
  rw [heq] at hcomp
  exact hcomp

private lemma tendsto_psi_deriv_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ =>
      t / (Real.sqrt (a ^ 2 + t ^ 2) * (1 + Real.sqrt (a ^ 2 + t ^ 2)) ^ 2))
      (𝓝[>] 0) (𝓝 0) := by
  have hcont : ContinuousAt
      (fun t : ℝ => t / (Real.sqrt (a ^ 2 + t ^ 2) * (1 + Real.sqrt (a ^ 2 + t ^ 2)) ^ 2)) 0 := by
    have hsq : ContinuousAt (fun t : ℝ => a ^ 2 + t ^ 2) 0 :=
      continuousAt_const.add (continuousAt_id.pow 2)
    have hsqrt : ContinuousAt (fun t : ℝ => Real.sqrt (a ^ 2 + t ^ 2)) 0 :=
      Real.continuous_sqrt.continuousAt.comp hsq
    have hden : ContinuousAt
        (fun t : ℝ => Real.sqrt (a ^ 2 + t ^ 2) * (1 + Real.sqrt (a ^ 2 + t ^ 2)) ^ 2) 0 :=
      hsqrt.mul ((continuousAt_const.add hsqrt).pow 2)
    have hne : Real.sqrt (a ^ 2 + 0 ^ 2) * (1 + Real.sqrt (a ^ 2 + 0 ^ 2)) ^ 2 ≠ 0 := by
      have : Real.sqrt (a ^ 2 + 0 ^ 2) = a := by simp [Real.sqrt_sq ha.le]
      rw [this]
      positivity
    exact continuousAt_id.div hden hne
  have hval : (0 : ℝ) / (Real.sqrt (a ^ 2 + 0 ^ 2) * (1 + Real.sqrt (a ^ 2 + 0 ^ 2)) ^ 2) = 0 := by
    simp
  simpa [hval] using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))

private lemma tendsto_inv_one_add_sq_zero (c : ℝ) :
    Tendsto (fun t : ℝ => c / (1 + t) ^ 2) (𝓝[>] 0) (𝓝 c) := by
  have hcont : ContinuousAt (fun t : ℝ => c / (1 + t) ^ 2) 0 :=
    continuousAt_const.div ((continuousAt_const.add continuousAt_id).pow 2) (by norm_num)
  have hval : c / (1 + (0 : ℝ)) ^ 2 = c := by norm_num
  simpa [hval] using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))

private lemma countable_zero_set_of_analytic {h : ℝ → ℝ}
    (ha : AnalyticOnNhd ℝ h (Set.Ioi 0)) (hne : ¬ ∀ t : ℝ, 0 < t → h t = 0) :
    {t : ℝ | 0 < t ∧ h t = 0}.Countable := by
  by_contra hunc
  let S : Set ℝ := {t : ℝ | 0 < t ∧ h t = 0}
  have hsub : S ⊆ ⋃ n : ℕ, S ∩ Set.Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) := by
    intro t ht
    obtain ⟨n₁, hn₁⟩ := exists_nat_gt (1 / t)
    obtain ⟨n₂, hn₂⟩ := exists_nat_gt t
    let n := max n₁ n₂
    refine Set.mem_iUnion.mpr ⟨n, ht, ?_, ?_⟩
    · have h1 : (1 : ℝ) / t < (n : ℝ) + 1 := by
        have : (n₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_left n₁ n₂
        linarith
      rw [div_le_iff₀ (by positivity)]
      have h2 := (div_lt_iff₀ ht.1).mp h1
      linarith
    · have : (n₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right n₁ n₂
      linarith
  have hex : ∃ n : ℕ, (S ∩ Set.Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)).Infinite := by
    by_contra hall
    push Not at hall
    apply hunc
    exact (Set.countable_iUnion (fun n => (hall n).countable)).mono hsub
  obtain ⟨n, hinf⟩ := hex
  let K : Set ℝ := Set.Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)
  obtain ⟨t₀, ht₀K, hacc⟩ :=
    hinf.exists_accPt_of_subset_isCompact isCompact_Icc Set.inter_subset_right
  have ht₀ : 0 < t₀ := lt_of_lt_of_le (by positivity) ht₀K.1
  have hfreq : ∃ᶠ t in 𝓝[≠] t₀, h t = 0 := by
    rw [frequently_nhdsWithin_iff]
    rw [accPt_iff_frequently] at hacc
    exact hacc.mono fun t ⟨hneq, htS, _⟩ => ⟨htS.2, hneq⟩
  have hzero : Set.EqOn h 0 (Set.Ioi 0) :=
    ha.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_Ioi ht₀ hfreq
  exact hne fun t ht => hzero ht

private lemma deriv_eq_zero_of_eq_zero_on_Ioi {h h' : ℝ → ℝ}
    (hzero : ∀ t : ℝ, 0 < t → h t = 0)
    (hderiv : ∀ t : ℝ, 0 < t → HasDerivAt h (h' t) t) :
    ∀ t : ℝ, 0 < t → h' t = 0 := by
  intro t ht
  have hev : h =ᶠ[𝓝 t] 0 := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    exact hzero x hx
  have hd0 : HasDerivAt h 0 t := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  exact (hderiv t ht).unique hd0

private lemma eq_of_mul_one_add_sq_eq {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (heq : s₁ * (1 + s₁) ^ 2 = s₂ * (1 + s₂) ^ 2) : s₁ = s₂ := by
  rcases lt_trichotomy s₁ s₂ with h | h | h
  · exfalso
    have hsq : (1 + s₁) ^ 2 < (1 + s₂) ^ 2 := by nlinarith
    have : s₁ * (1 + s₁) ^ 2 < s₂ * (1 + s₂) ^ 2 := by nlinarith
    linarith
  · exact h
  · exfalso
    have hsq : (1 + s₂) ^ 2 < (1 + s₁) ^ 2 := by nlinarith
    have : s₂ * (1 + s₂) ^ 2 < s₁ * (1 + s₁) ^ 2 := by nlinarith
    linarith

/-! ## Section 2: Countable collision sets for Flavor A and Flavor B -/

private lemma bad_B_case2_countable (c a₂ : ℝ) :
    {t : ℝ | 0 < t ∧ c = psi a₂ t}.Countable := by
  let h : ℝ → ℝ := fun t => c - psi a₂ t
  have ha : AnalyticOnNhd ℝ h (Set.Ioi 0) := fun t ht =>
    analyticAt_const.sub (analyticAt_psi a₂ ht)
  have hne : ¬ ∀ t : ℝ, 0 < t → h t = 0 := by
    intro hzero
    have hd : ∀ t : ℝ, 0 < t → HasDerivAt h
        (-(t / (Real.sqrt (a₂ ^ 2 + t ^ 2) * (1 + Real.sqrt (a₂ ^ 2 + t ^ 2)) ^ 2))) t :=
      fun t ht => (hasDerivAt_psi a₂ ht).const_sub c
    have h1 := deriv_eq_zero_of_eq_zero_on_Ioi hzero hd 1 zero_lt_one
    have hpos : 0 < (1 : ℝ) / (Real.sqrt (a₂ ^ 2 + 1 ^ 2) * (1 + Real.sqrt (a₂ ^ 2 + 1 ^ 2)) ^ 2) := by
      have : 0 < Real.sqrt (a₂ ^ 2 + 1 ^ 2) := Real.sqrt_pos.mpr (by positivity)
      positivity
    linarith
  have hc := countable_zero_set_of_analytic ha hne
  refine hc.mono fun t ht => ?_
  exact ⟨ht.1, sub_eq_zero.mpr ht.2⟩

private lemma bad_B_case3_countable {c a₁ a₂ : ℝ} (hc0 : c ≠ 0) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) :
    {t : ℝ | 0 < t ∧ c + psi a₁ t = psi a₂ t}.Countable := by
  let h : ℝ → ℝ := fun t => c + psi a₁ t - psi a₂ t
  have ha : AnalyticOnNhd ℝ h (Set.Ioi 0) := fun t ht =>
    (analyticAt_const.add (analyticAt_psi a₁ ht)).sub (analyticAt_psi a₂ ht)
  have hne : ¬ ∀ t : ℝ, 0 < t → h t = 0 := by
    intro hzero
    have hd : ∀ t : ℝ, 0 < t → HasDerivAt h
        (t / (Real.sqrt (a₁ ^ 2 + t ^ 2) * (1 + Real.sqrt (a₁ ^ 2 + t ^ 2)) ^ 2) -
         t / (Real.sqrt (a₂ ^ 2 + t ^ 2) * (1 + Real.sqrt (a₂ ^ 2 + t ^ 2)) ^ 2)) t :=
      fun t ht => ((hasDerivAt_psi a₁ ht).const_add c).sub (hasDerivAt_psi a₂ ht)
    have hd1 := deriv_eq_zero_of_eq_zero_on_Ioi hzero hd 1 zero_lt_one
    set s₁ := Real.sqrt (a₁ ^ 2 + 1 ^ 2)
    set s₂ := Real.sqrt (a₂ ^ 2 + 1 ^ 2)
    have hs₁ : 0 < s₁ := Real.sqrt_pos.mpr (by positivity)
    have hs₂ : 0 < s₂ := Real.sqrt_pos.mpr (by positivity)
    have hdiv : 1 / (s₁ * (1 + s₁) ^ 2) = 1 / (s₂ * (1 + s₂) ^ 2) := sub_eq_zero.mp hd1
    have hmul : s₁ * (1 + s₁) ^ 2 = s₂ * (1 + s₂) ^ 2 := by
      have hp1 : s₁ * (1 + s₁) ^ 2 ≠ 0 := by positivity
      have hp2 : s₂ * (1 + s₂) ^ 2 ≠ 0 := by positivity
      field_simp [hp1, hp2] at hdiv
      linarith
    have hseq : s₁ = s₂ := eq_of_mul_one_add_sq_eq hs₁ hs₂ hmul
    have ha_eq : a₁ = a₂ := by
      have hsq : a₁ ^ 2 + 1 ^ 2 = a₂ ^ 2 + 1 ^ 2 := by
        have := congrArg (fun x => x ^ 2) hseq
        rwa [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at this
      nlinarith
    have h1 := hzero 1 zero_lt_one
    simp only [h, ha_eq, add_sub_cancel_right] at h1
    exact hc0 h1
  have hcnt := countable_zero_set_of_analytic ha hne
  refine hcnt.mono fun t ht => ?_
  exact ⟨ht.1, sub_eq_zero.mpr ht.2⟩

private lemma bad_A_case2_countable {v₁ v₂ y a₁ a₂ : ℝ} {q₂ : ℚ}
    (hq₂ : q₂ ≠ 0) (ha₂ : 0 ≤ a₂) (hv₂ : a₂ = 0 → v₂ = 0)
    (hmiss : v₁ + phi a₁ ≠ y) :
    {t : ℝ | 0 < t ∧ v₁ + phi a₁ = v₂ + (q₂ : ℝ) * (y - phi t) + psi a₂ t}.Countable := by
  let h : ℝ → ℝ := fun t =>
    (v₁ + phi a₁ - v₂ - (q₂ : ℝ) * y) + (q₂ : ℝ) * phi t - psi a₂ t
  have ha : AnalyticOnNhd ℝ h (Set.Ioi 0) := fun t ht =>
    (analyticAt_const.add (analyticAt_const.mul (analyticAt_phi ht))).sub (analyticAt_psi a₂ ht)
  have hne : ¬ ∀ t : ℝ, 0 < t → h t = 0 := by
    intro hzero
    rcases eq_or_lt_of_le ha₂ with ha2z | ha2pos
    · have ha20 : a₂ = 0 := ha2z.symm
      have hv20 : v₂ = 0 := hv₂ ha20
      have hd : ∀ t : ℝ, 0 < t → HasDerivAt h (((q₂ : ℝ) - 1) / (1 + t) ^ 2) t := by
        intro t ht
        have hev : h =ᶠ[𝓝 t] fun x => (v₁ + phi a₁ - (q₂ : ℝ) * y) + ((q₂ : ℝ) - 1) * phi x := by
          filter_upwards [Ioi_mem_nhds ht] with x hx
          simp only [h, ha20, hv20, psi_zero hx]
          ring
        have h1 := (((hasDerivAt_phi ht).const_mul ((q₂ : ℝ) - 1)).const_add
          (v₁ + phi a₁ - (q₂ : ℝ) * y)).congr_of_eventuallyEq hev
        have hval : ((q₂ : ℝ) - 1) * (1 / (1 + t) ^ 2) = ((q₂ : ℝ) - 1) / (1 + t) ^ 2 := by ring
        rw [hval] at h1
        exact h1
      have hd1 := deriv_eq_zero_of_eq_zero_on_Ioi hzero hd 1 zero_lt_one
      have hq1 : (q₂ : ℝ) = 1 := by
        have : ((q₂ : ℝ) - 1) / (1 + (1 : ℝ)) ^ 2 = 0 := hd1
        linarith
      have h1 := hzero 1 zero_lt_one
      simp only [h, ha20, hv20, psi_zero zero_lt_one, hq1] at h1
      exact hmiss (by linarith)
    · have hd : ∀ t : ℝ, 0 < t → HasDerivAt h
          ((q₂ : ℝ) / (1 + t) ^ 2 -
           t / (Real.sqrt (a₂ ^ 2 + t ^ 2) * (1 + Real.sqrt (a₂ ^ 2 + t ^ 2)) ^ 2)) t := by
        intro t ht
        have h1 := (((hasDerivAt_phi ht).const_mul (q₂ : ℝ)).const_add
          (v₁ + phi a₁ - v₂ - (q₂ : ℝ) * y)).sub (hasDerivAt_psi a₂ ht)
        have hval : (q₂ : ℝ) * (1 / (1 + t) ^ 2) -
            t / (Real.sqrt (a₂ ^ 2 + t ^ 2) * (1 + Real.sqrt (a₂ ^ 2 + t ^ 2)) ^ 2) =
            (q₂ : ℝ) / (1 + t) ^ 2 -
            t / (Real.sqrt (a₂ ^ 2 + t ^ 2) * (1 + Real.sqrt (a₂ ^ 2 + t ^ 2)) ^ 2) := by ring
        rw [hval] at h1
        exact h1
      have hd0 := deriv_eq_zero_of_eq_zero_on_Ioi hzero hd
      have htend : Tendsto (fun t : ℝ =>
          (q₂ : ℝ) / (1 + t) ^ 2 -
          t / (Real.sqrt (a₂ ^ 2 + t ^ 2) * (1 + Real.sqrt (a₂ ^ 2 + t ^ 2)) ^ 2))
          (𝓝[>] 0) (𝓝 ((q₂ : ℝ) - 0)) :=
        (tendsto_inv_one_add_sq_zero (q₂ : ℝ)).sub (tendsto_psi_deriv_zero ha2pos)
      have htend0 : Tendsto (fun t : ℝ =>
          (q₂ : ℝ) / (1 + t) ^ 2 -
          t / (Real.sqrt (a₂ ^ 2 + t ^ 2) * (1 + Real.sqrt (a₂ ^ 2 + t ^ 2)) ^ 2))
          (𝓝[>] 0) (𝓝 0) :=
        tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (hd0 t ht).symm)
      have hq0 : (q₂ : ℝ) = 0 := by
        have := tendsto_nhds_unique htend htend0
        linarith
      exact hq₂ (by exact_mod_cast hq0)
  have hcnt := countable_zero_set_of_analytic ha hne
  refine hcnt.mono fun t ht => ?_
  exact ⟨ht.1, by simp only [h]; linarith [ht.2]⟩

private lemma bad_A_case3_countable {v₁ v₂ y a₁ a₂ : ℝ} {q₁ q₂ : ℚ}
    (hy : 0 < y) (hne_pair : (v₁, q₁) ≠ (v₂, q₂))
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hv₁ : a₁ = 0 → v₁ = 0) (hv₂ : a₂ = 0 → v₂ = 0) :
    {t : ℝ | 0 < t ∧
      v₁ + (q₁ : ℝ) * (y - phi t) + psi a₁ t =
      v₂ + (q₂ : ℝ) * (y - phi t) + psi a₂ t}.Countable := by
  let h : ℝ → ℝ := fun t =>
    (v₁ - v₂ + ((q₁ : ℝ) - (q₂ : ℝ)) * y) +
      ((q₂ : ℝ) - (q₁ : ℝ)) * phi t + psi a₁ t - psi a₂ t
  have ha : AnalyticOnNhd ℝ h (Set.Ioi 0) := fun t ht =>
    ((analyticAt_const.add (analyticAt_const.mul (analyticAt_phi ht))).add
      (analyticAt_psi a₁ ht)).sub (analyticAt_psi a₂ ht)
  have hne : ¬ ∀ t : ℝ, 0 < t → h t = 0 := by
    intro hzero
    rcases eq_or_lt_of_le ha₁ with ha1z | ha1pos <;>
    rcases eq_or_lt_of_le ha₂ with ha2z | ha2pos
    · -- a₁ = 0, a₂ = 0 -> v₁ = 0, v₂ = 0
      have ha10 : a₁ = 0 := ha1z.symm
      have ha20 : a₂ = 0 := ha2z.symm
      have hv10 : v₁ = 0 := hv₁ ha10
      have hv20 : v₂ = 0 := hv₂ ha20
      have ht0 : 0 < y / 2 := by positivity
      have hphi_lt : phi (y / 2) < y := by
        unfold phi
        rw [div_lt_iff₀ (by positivity)]
        nlinarith
      have hz := hzero (y / 2) ht0
      simp only [h, ha10, ha20, hv10, hv20, psi_zero ht0] at hz
      have hfac : ((q₁ : ℝ) - (q₂ : ℝ)) * (y - phi (y / 2)) = 0 := by linarith
      have hqeq : (q₁ : ℝ) = (q₂ : ℝ) := by
        rcases mul_eq_zero.mp hfac with hq | hy0
        · linarith
        · linarith
      have hqeq' : q₁ = q₂ := by exact_mod_cast hqeq
      exact hne_pair (Prod.ext (by rw [hv10, hv20]) hqeq')
    · -- a₁ = 0, a₂ > 0
      have ha10 : a₁ = 0 := ha1z.symm
      have hd : ∀ t : ℝ, 0 < t → HasDerivAt h
          (((q₂ : ℝ) - (q₁ : ℝ) + 1) / (1 + t) ^ 2 -
           t / (Real.sqrt (a₂ ^ 2 + t ^ 2) * (1 + Real.sqrt (a₂ ^ 2 + t ^ 2)) ^ 2)) t := by
        intro t ht
        have hev : h =ᶠ[𝓝 t] fun x =>
            (v₁ - v₂ + ((q₁ : ℝ) - (q₂ : ℝ)) * y) +
              ((q₂ : ℝ) - (q₁ : ℝ) + 1) * phi x - psi a₂ x := by
          filter_upwards [Ioi_mem_nhds ht] with x hx
          simp only [h, ha10, psi_zero hx]
          ring
        have h1 := ((((hasDerivAt_phi ht).const_mul ((q₂ : ℝ) - (q₁ : ℝ) + 1)).const_add
          (v₁ - v₂ + ((q₁ : ℝ) - (q₂ : ℝ)) * y)).sub (hasDerivAt_psi a₂ ht)).congr_of_eventuallyEq hev
        have hval : ((q₂ : ℝ) - (q₁ : ℝ) + 1) * (1 / (1 + t) ^ 2) -
            t / (Real.sqrt (a₂ ^ 2 + t ^ 2) * (1 + Real.sqrt (a₂ ^ 2 + t ^ 2)) ^ 2) =
            ((q₂ : ℝ) - (q₁ : ℝ) + 1) / (1 + t) ^ 2 -
            t / (Real.sqrt (a₂ ^ 2 + t ^ 2) * (1 + Real.sqrt (a₂ ^ 2 + t ^ 2)) ^ 2) := by ring
        rw [hval] at h1
        exact h1
      have hd0 := deriv_eq_zero_of_eq_zero_on_Ioi hzero hd
      have htend : Tendsto (fun t : ℝ =>
          ((q₂ : ℝ) - (q₁ : ℝ) + 1) / (1 + t) ^ 2 -
          t / (Real.sqrt (a₂ ^ 2 + t ^ 2) * (1 + Real.sqrt (a₂ ^ 2 + t ^ 2)) ^ 2))
          (𝓝[>] 0) (𝓝 (((q₂ : ℝ) - (q₁ : ℝ) + 1) - 0)) :=
        (tendsto_inv_one_add_sq_zero _).sub (tendsto_psi_deriv_zero ha2pos)
      have htend0 : Tendsto (fun t : ℝ =>
          ((q₂ : ℝ) - (q₁ : ℝ) + 1) / (1 + t) ^ 2 -
          t / (Real.sqrt (a₂ ^ 2 + t ^ 2) * (1 + Real.sqrt (a₂ ^ 2 + t ^ 2)) ^ 2))
          (𝓝[>] 0) (𝓝 0) :=
        tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (hd0 t ht).symm)
      have hcoeff : (q₂ : ℝ) - (q₁ : ℝ) + 1 = 0 := by
        have := tendsto_nhds_unique htend htend0
        linarith
      have h1 := hd0 1 zero_lt_one
      rw [hcoeff, zero_div, zero_sub] at h1
      have hpos : 0 < (1 : ℝ) / (Real.sqrt (a₂ ^ 2 + 1 ^ 2) * (1 + Real.sqrt (a₂ ^ 2 + 1 ^ 2)) ^ 2) := by
        have : 0 < Real.sqrt (a₂ ^ 2 + 1 ^ 2) := Real.sqrt_pos.mpr (by positivity)
        positivity
      linarith
    · -- a₁ > 0, a₂ = 0
      have ha20 : a₂ = 0 := ha2z.symm
      have hd : ∀ t : ℝ, 0 < t → HasDerivAt h
          (((q₂ : ℝ) - (q₁ : ℝ) - 1) / (1 + t) ^ 2 +
           t / (Real.sqrt (a₁ ^ 2 + t ^ 2) * (1 + Real.sqrt (a₁ ^ 2 + t ^ 2)) ^ 2)) t := by
        intro t ht
        have hev : h =ᶠ[𝓝 t] fun x =>
            (v₁ - v₂ + ((q₁ : ℝ) - (q₂ : ℝ)) * y) +
              ((q₂ : ℝ) - (q₁ : ℝ) - 1) * phi x + psi a₁ x := by
          filter_upwards [Ioi_mem_nhds ht] with x hx
          simp only [h, ha20, psi_zero hx]
          ring
        have h1 := ((((hasDerivAt_phi ht).const_mul ((q₂ : ℝ) - (q₁ : ℝ) - 1)).const_add
          (v₁ - v₂ + ((q₁ : ℝ) - (q₂ : ℝ)) * y)).add (hasDerivAt_psi a₁ ht)).congr_of_eventuallyEq hev
        have hval : ((q₂ : ℝ) - (q₁ : ℝ) - 1) * (1 / (1 + t) ^ 2) +
            t / (Real.sqrt (a₁ ^ 2 + t ^ 2) * (1 + Real.sqrt (a₁ ^ 2 + t ^ 2)) ^ 2) =
            ((q₂ : ℝ) - (q₁ : ℝ) - 1) / (1 + t) ^ 2 +
            t / (Real.sqrt (a₁ ^ 2 + t ^ 2) * (1 + Real.sqrt (a₁ ^ 2 + t ^ 2)) ^ 2) := by ring
        rw [hval] at h1
        exact h1
      have hd0 := deriv_eq_zero_of_eq_zero_on_Ioi hzero hd
      have htend : Tendsto (fun t : ℝ =>
          ((q₂ : ℝ) - (q₁ : ℝ) - 1) / (1 + t) ^ 2 +
          t / (Real.sqrt (a₁ ^ 2 + t ^ 2) * (1 + Real.sqrt (a₁ ^ 2 + t ^ 2)) ^ 2))
          (𝓝[>] 0) (𝓝 (((q₂ : ℝ) - (q₁ : ℝ) - 1) + 0)) :=
        (tendsto_inv_one_add_sq_zero _).add (tendsto_psi_deriv_zero ha1pos)
      have htend0 : Tendsto (fun t : ℝ =>
          ((q₂ : ℝ) - (q₁ : ℝ) - 1) / (1 + t) ^ 2 +
          t / (Real.sqrt (a₁ ^ 2 + t ^ 2) * (1 + Real.sqrt (a₁ ^ 2 + t ^ 2)) ^ 2))
          (𝓝[>] 0) (𝓝 0) :=
        tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (hd0 t ht).symm)
      have hcoeff : (q₂ : ℝ) - (q₁ : ℝ) - 1 = 0 := by
        have := tendsto_nhds_unique htend htend0
        linarith
      have h1 := hd0 1 zero_lt_one
      rw [hcoeff, zero_div, zero_add] at h1
      have hpos : 0 < (1 : ℝ) / (Real.sqrt (a₁ ^ 2 + 1 ^ 2) * (1 + Real.sqrt (a₁ ^ 2 + 1 ^ 2)) ^ 2) := by
        have : 0 < Real.sqrt (a₁ ^ 2 + 1 ^ 2) := Real.sqrt_pos.mpr (by positivity)
        positivity
      linarith
    · -- a₁ > 0, a₂ > 0
      have hd : ∀ t : ℝ, 0 < t → HasDerivAt h
          (((q₂ : ℝ) - (q₁ : ℝ)) / (1 + t) ^ 2 +
           t / (Real.sqrt (a₁ ^ 2 + t ^ 2) * (1 + Real.sqrt (a₁ ^ 2 + t ^ 2)) ^ 2) -
           t / (Real.sqrt (a₂ ^ 2 + t ^ 2) * (1 + Real.sqrt (a₂ ^ 2 + t ^ 2)) ^ 2)) t := by
        intro t ht
        have h1 := ((((hasDerivAt_phi ht).const_mul ((q₂ : ℝ) - (q₁ : ℝ))).const_add
          (v₁ - v₂ + ((q₁ : ℝ) - (q₂ : ℝ)) * y)).add
          (hasDerivAt_psi a₁ ht)).sub (hasDerivAt_psi a₂ ht)
        have hval : ((q₂ : ℝ) - (q₁ : ℝ)) * (1 / (1 + t) ^ 2) +
            t / (Real.sqrt (a₁ ^ 2 + t ^ 2) * (1 + Real.sqrt (a₁ ^ 2 + t ^ 2)) ^ 2) -
            t / (Real.sqrt (a₂ ^ 2 + t ^ 2) * (1 + Real.sqrt (a₂ ^ 2 + t ^ 2)) ^ 2) =
            ((q₂ : ℝ) - (q₁ : ℝ)) / (1 + t) ^ 2 +
            t / (Real.sqrt (a₁ ^ 2 + t ^ 2) * (1 + Real.sqrt (a₁ ^ 2 + t ^ 2)) ^ 2) -
            t / (Real.sqrt (a₂ ^ 2 + t ^ 2) * (1 + Real.sqrt (a₂ ^ 2 + t ^ 2)) ^ 2) := by ring
        rw [hval] at h1
        exact h1
      have hd0 := deriv_eq_zero_of_eq_zero_on_Ioi hzero hd
      have htend : Tendsto (fun t : ℝ =>
          ((q₂ : ℝ) - (q₁ : ℝ)) / (1 + t) ^ 2 +
          t / (Real.sqrt (a₁ ^ 2 + t ^ 2) * (1 + Real.sqrt (a₁ ^ 2 + t ^ 2)) ^ 2) -
          t / (Real.sqrt (a₂ ^ 2 + t ^ 2) * (1 + Real.sqrt (a₂ ^ 2 + t ^ 2)) ^ 2))
          (𝓝[>] 0) (𝓝 (((q₂ : ℝ) - (q₁ : ℝ)) + 0 - 0)) :=
        ((tendsto_inv_one_add_sq_zero _).add (tendsto_psi_deriv_zero ha1pos)).sub
          (tendsto_psi_deriv_zero ha2pos)
      have htend0 : Tendsto (fun t : ℝ =>
          ((q₂ : ℝ) - (q₁ : ℝ)) / (1 + t) ^ 2 +
          t / (Real.sqrt (a₁ ^ 2 + t ^ 2) * (1 + Real.sqrt (a₁ ^ 2 + t ^ 2)) ^ 2) -
          t / (Real.sqrt (a₂ ^ 2 + t ^ 2) * (1 + Real.sqrt (a₂ ^ 2 + t ^ 2)) ^ 2))
          (𝓝[>] 0) (𝓝 0) :=
        tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (hd0 t ht).symm)
      have hqeq : (q₁ : ℝ) = (q₂ : ℝ) := by
        have := tendsto_nhds_unique htend htend0
        linarith
      have hqeq' : q₁ = q₂ := by exact_mod_cast hqeq
      have hd1 := hd0 1 zero_lt_one
      rw [hqeq, sub_self, zero_div, zero_add] at hd1
      set s₁ := Real.sqrt (a₁ ^ 2 + 1 ^ 2)
      set s₂ := Real.sqrt (a₂ ^ 2 + 1 ^ 2)
      have hs₁ : 0 < s₁ := Real.sqrt_pos.mpr (by positivity)
      have hs₂ : 0 < s₂ := Real.sqrt_pos.mpr (by positivity)
      have hdiv : 1 / (s₁ * (1 + s₁) ^ 2) = 1 / (s₂ * (1 + s₂) ^ 2) := sub_eq_zero.mp hd1
      have hmul : s₁ * (1 + s₁) ^ 2 = s₂ * (1 + s₂) ^ 2 := by
        have hp1 : s₁ * (1 + s₁) ^ 2 ≠ 0 := by positivity
        have hp2 : s₂ * (1 + s₂) ^ 2 ≠ 0 := by positivity
        field_simp [hp1, hp2] at hdiv
        linarith
      have hseq : s₁ = s₂ := eq_of_mul_one_add_sq_eq hs₁ hs₂ hmul
      have ha_eq : a₁ = a₂ := by
        have hsq : a₁ ^ 2 + 1 ^ 2 = a₂ ^ 2 + 1 ^ 2 := by
          have := congrArg (fun x => x ^ 2) hseq
          rwa [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at this
        nlinarith
      have h1 := hzero 1 zero_lt_one
      simp only [h, hqeq, ha_eq, sub_self, zero_mul, add_zero, add_sub_cancel_right] at h1
      exact hne_pair (Prod.ext (sub_eq_zero.mp h1) hqeq')
  have hcnt := countable_zero_set_of_analytic ha hne
  refine hcnt.mono fun t ht => ?_
  exact ⟨ht.1, by simp only [h]; linarith [ht.2]⟩

/-! ## Section 3: Partial states and 1-step extensions (Flavor A and Flavor B) -/

private structure PState where
  V : Submodule ℚ ℝ
  N : ℝ → ℝ
  N_zero : N 0 = 0
  N_pos : ∀ v ∈ V, v ≠ 0 → 0 < N v
  N_neg : ∀ v ∈ V, N (-v) = N v
  N_add : ∀ u ∈ V, ∀ v ∈ V, N (u + v) ≤ N u + N v
  inj : Set.InjOn (fun x => x + phi (N x)) {x : ℝ | x ∈ V ∧ 0 < x}

private noncomputable def PState.f (S : PState) (x : ℝ) : ℝ := x + phi (S.N x)

private lemma PState.N_nonneg (S : PState) {v : ℝ} (hv : v ∈ S.V) : 0 ≤ S.N v := by
  by_cases h0 : v = 0
  · subst h0; rw [S.N_zero]
  · exact (S.N_pos v hv h0).le

private lemma PState.eq_zero_of_N_eq_zero (S : PState) {v : ℝ} (hv : v ∈ S.V)
    (hN : S.N v = 0) : v = 0 := by
  by_contra h0
  linarith [S.N_pos v hv h0]

private def Extends (S₁ S₂ : PState) : Prop :=
  S₁.V ≤ S₂.V ∧ ∀ v ∈ S₁.V, S₂.N v = S₁.N v

private lemma Extends.refl (S : PState) : Extends S S := ⟨le_rfl, fun _ _ => rfl⟩

private lemma Extends.trans {S₁ S₂ S₃ : PState} (h12 : Extends S₁ S₂) (h23 : Extends S₂ S₃) :
    Extends S₁ S₃ :=
  ⟨h12.1.trans h23.1, fun v hv => (h23.2 v (h12.1 hv)).trans (h12.2 v hv)⟩

private noncomputable def dummyState : PState where
  V := ⊥
  N := fun _ => 0
  N_zero := rfl
  N_pos := fun v hv hne => False.elim (hne ((Submodule.mem_bot ℚ).mp hv))
  N_neg := fun _ _ => rfl
  N_add := fun _ _ _ _ => by norm_num
  inj := fun x hx => by
    have : x = 0 := (Submodule.mem_bot ℚ).mp hx.1
    linarith [hx.2]

private lemma mem_sup_span_iff (V : Submodule ℚ ℝ) (x₀ z : ℝ) :
    z ∈ V ⊔ Submodule.span ℚ ({x₀} : Set ℝ) ↔
      ∃ v ∈ V, ∃ q : ℚ, z = v + (q : ℝ) * x₀ := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨v, hv, w, hw, rfl⟩
    rw [Submodule.mem_span_singleton] at hw
    rcases hw with ⟨q, rfl⟩
    exact ⟨v, hv, q, by simp [Rat.smul_def]⟩
  · rintro ⟨v, hv, q, rfl⟩
    refine ⟨v, hv, q • x₀, Submodule.mem_span_singleton.mpr ⟨q, rfl⟩, ?_⟩
    simp [Rat.smul_def]

private lemma unique_decomp {V : Submodule ℚ ℝ} {x₀ : ℝ} (hx₀ : x₀ ∉ V)
    {v₁ v₂ : ℝ} (hv₁ : v₁ ∈ V) (hv₂ : v₂ ∈ V) {q₁ q₂ : ℚ}
    (heq : v₁ + (q₁ : ℝ) * x₀ = v₂ + (q₂ : ℝ) * x₀) : v₁ = v₂ ∧ q₁ = q₂ := by
  have hq : q₁ = q₂ := by
    by_contra hne
    have hdiff : q₁ - q₂ ≠ 0 := sub_ne_zero.mpr hne
    have hmem : (q₁ - q₂)⁻¹ • (v₂ - v₁) ∈ V := V.smul_mem _ (V.sub_mem hv₂ hv₁)
    have hx_eq : (q₁ - q₂)⁻¹ • (v₂ - v₁) = x₀ := by
      rw [Rat.smul_def]
      have hcast : ((q₁ - q₂ : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hdiff
      have h1 : ((q₁ - q₂ : ℚ) : ℝ) * x₀ = v₂ - v₁ := by
        push_cast
        linarith
      calc
        (((q₁ - q₂)⁻¹ : ℚ) : ℝ) * (v₂ - v₁)
            = ((q₁ - q₂ : ℚ) : ℝ)⁻¹ * (((q₁ - q₂ : ℚ) : ℝ) * x₀) := by rw [Rat.cast_inv, h1]
        _ = x₀ := inv_mul_cancel_left₀ hcast x₀
    exact hx₀ (hx_eq ▸ hmem)
  subst hq
  exact ⟨by linarith, rfl⟩

private noncomputable def extN (S : PState) (x₀ t z : ℝ) : ℝ :=
  if h : ∃ v ∈ S.V, ∃ q : ℚ, z = v + (q : ℝ) * x₀ then
    let v := h.choose
    let q := h.choose_spec.2.choose
    if q = 0 then S.N v else Real.sqrt ((S.N v) ^ 2 + t ^ 2)
  else 0

private lemma extN_eq (S : PState) {x₀ t : ℝ} (hx₀ : x₀ ∉ S.V)
    {v : ℝ} (hv : v ∈ S.V) (q : ℚ) :
    extN S x₀ t (v + (q : ℝ) * x₀) =
      if q = 0 then S.N v else Real.sqrt ((S.N v) ^ 2 + t ^ 2) := by
  have hex : ∃ v' ∈ S.V, ∃ q' : ℚ, v + (q : ℝ) * x₀ = v' + (q' : ℝ) * x₀ :=
    ⟨v, hv, q, rfl⟩
  unfold extN
  rw [dif_pos hex]
  have hv' : hex.choose ∈ S.V := hex.choose_spec.1
  have heq : v + (q : ℝ) * x₀ = hex.choose + (hex.choose_spec.2.choose : ℝ) * x₀ :=
    hex.choose_spec.2.choose_spec
  obtain ⟨hv_eq, hq_eq⟩ := unique_decomp hx₀ hv hv' heq
  dsimp only
  rw [← hq_eq, ← hv_eq]

private lemma extN_agree (S : PState) {x₀ t : ℝ} (hx₀ : x₀ ∉ S.V)
    {v : ℝ} (hv : v ∈ S.V) : extN S x₀ t v = S.N v := by
  have h := extN_eq S hx₀ hv (0 : ℚ) (t := t)
  simpa using h

private lemma extN_zero (S : PState) {x₀ t : ℝ} (hx₀ : x₀ ∉ S.V) :
    extN S x₀ t 0 = 0 := by
  rw [extN_agree S hx₀ S.V.zero_mem, S.N_zero]

private lemma extN_pos (S : PState) {x₀ t : ℝ} (hx₀ : x₀ ∉ S.V) (ht : 0 < t)
    {z : ℝ} (hz : z ∈ S.V ⊔ Submodule.span ℚ ({x₀} : Set ℝ)) (hne : z ≠ 0) :
    0 < extN S x₀ t z := by
  obtain ⟨v, hv, q, rfl⟩ := (mem_sup_span_iff S.V x₀ z).mp hz
  rw [extN_eq S hx₀ hv q]
  split_ifs with hq
  · subst hq
    simp only [Rat.cast_zero, zero_mul, add_zero] at hne
    exact S.N_pos v hv hne
  · exact Real.sqrt_pos.mpr (by positivity)

private lemma extN_neg (S : PState) {x₀ t : ℝ} (hx₀ : x₀ ∉ S.V)
    {z : ℝ} (hz : z ∈ S.V ⊔ Submodule.span ℚ ({x₀} : Set ℝ)) :
    extN S x₀ t (-z) = extN S x₀ t z := by
  obtain ⟨v, hv, q, rfl⟩ := (mem_sup_span_iff S.V x₀ z).mp hz
  have hneg : -(v + (q : ℝ) * x₀) = (-v) + ((-q : ℚ) : ℝ) * x₀ := by push_cast; ring
  rw [hneg, extN_eq S hx₀ (S.V.neg_mem hv) (-q), extN_eq S hx₀ hv q, S.N_neg v hv]
  simp

private lemma extN_add (S : PState) {x₀ t : ℝ} (hx₀ : x₀ ∉ S.V) (ht : 0 < t)
    {z₁ z₂ : ℝ} (hz₁ : z₁ ∈ S.V ⊔ Submodule.span ℚ ({x₀} : Set ℝ))
    (hz₂ : z₂ ∈ S.V ⊔ Submodule.span ℚ ({x₀} : Set ℝ)) :
    extN S x₀ t (z₁ + z₂) ≤ extN S x₀ t z₁ + extN S x₀ t z₂ := by
  obtain ⟨v₁, hv₁, q₁, rfl⟩ := (mem_sup_span_iff S.V x₀ z₁).mp hz₁
  obtain ⟨v₂, hv₂, q₂, rfl⟩ := (mem_sup_span_iff S.V x₀ z₂).mp hz₂
  have hsum : (v₁ + (q₁ : ℝ) * x₀) + (v₂ + (q₂ : ℝ) * x₀) =
      (v₁ + v₂) + ((q₁ + q₂ : ℚ) : ℝ) * x₀ := by push_cast; ring
  rw [hsum, extN_eq S hx₀ (S.V.add_mem hv₁ hv₂) (q₁ + q₂),
      extN_eq S hx₀ hv₁ q₁, extN_eq S hx₀ hv₂ q₂]
  let θ : ℚ → ℝ := fun q => if q = 0 then 0 else t
  have hrew : ∀ (v : ℝ) (_ : v ∈ S.V) (q : ℚ),
      (if q = 0 then S.N v else Real.sqrt ((S.N v) ^ 2 + t ^ 2)) =
        Real.sqrt ((S.N v) ^ 2 + (θ q) ^ 2) := by
    intro v hv q
    by_cases hq : q = 0
    · simp [hq, θ, Real.sqrt_sq (S.N_nonneg hv)]
    · simp [hq, θ]
  rw [hrew _ (S.V.add_mem hv₁ hv₂) _, hrew _ hv₁ _, hrew _ hv₂ _]
  have hθ_nonneg : ∀ q : ℚ, 0 ≤ θ q := fun q => by
    by_cases hq : q = 0 <;> simp [θ, hq, ht.le]
  have hθ_add : θ (q₁ + q₂) ≤ θ q₁ + θ q₂ := by
    by_cases h12 : q₁ + q₂ = 0
    · simp only [θ, h12, ↓reduceIte]
      exact add_nonneg (hθ_nonneg q₁) (hθ_nonneg q₂)
    · have hne : q₁ ≠ 0 ∨ q₂ ≠ 0 := by
        by_contra h
        push Not at h
        exact h12 (by simp [h.1, h.2])
      rcases hne with h1 | h2
      · simp only [θ, h12, h1, ↓reduceIte]
        linarith [hθ_nonneg q₂]
      · simp only [θ, h12, h2, ↓reduceIte]
        linarith [hθ_nonneg q₁]
  have hNadd := S.N_add v₁ hv₁ v₂ hv₂
  have hN1 := S.N_nonneg hv₁
  have hN2 := S.N_nonneg hv₂
  have hN12 := S.N_nonneg (S.V.add_mem hv₁ hv₂)
  calc
    Real.sqrt ((S.N (v₁ + v₂)) ^ 2 + (θ (q₁ + q₂)) ^ 2)
        ≤ Real.sqrt ((S.N v₁ + S.N v₂) ^ 2 + (θ q₁ + θ q₂) ^ 2) := by
      apply Real.sqrt_le_sqrt
      have hs1 : (S.N (v₁ + v₂)) ^ 2 ≤ (S.N v₁ + S.N v₂) ^ 2 := by nlinarith
      have hs2 : (θ (q₁ + q₂)) ^ 2 ≤ (θ q₁ + θ q₂) ^ 2 := by
        have := hθ_nonneg (q₁ + q₂)
        nlinarith
      linarith
    _ ≤ Real.sqrt ((S.N v₁) ^ 2 + (θ q₁) ^ 2) + Real.sqrt ((S.N v₂) ^ 2 + (θ q₂) ^ 2) :=
      minkowski2 hN1 hN2 (hθ_nonneg q₁) (hθ_nonneg q₂)

/-! ## Section 4: Cardinal helpers and existence of Flavor A & Flavor B extensions -/

private lemma mk_rat_le_aleph0 : Cardinal.mk ℚ ≤ ℵ₀ := Cardinal.mk_le_aleph0

private lemma mk_sup_span_le (V : Submodule ℚ ℝ) (x₀ : ℝ) {c : Cardinal.{0}}
    (hc : ℵ₀ ≤ c) (hV : Cardinal.mk V ≤ c) :
    Cardinal.mk (V ⊔ Submodule.span ℚ ({x₀} : Set ℝ) : Submodule ℚ ℝ) ≤ c := by
  let g : V × ℚ → (V ⊔ Submodule.span ℚ ({x₀} : Set ℝ) : Submodule ℚ ℝ) :=
    fun p => ⟨p.1.1 + (p.2 : ℝ) * x₀,
      (mem_sup_span_iff V x₀ _).mpr ⟨p.1.1, p.1.2, p.2, rfl⟩⟩
  have hsurj : Function.Surjective g := by
    rintro ⟨z, hz⟩
    obtain ⟨v, hv, q, rfl⟩ := (mem_sup_span_iff V x₀ z).mp hz
    exact ⟨(⟨v, hv⟩, q), rfl⟩
  calc
    Cardinal.mk (V ⊔ Submodule.span ℚ ({x₀} : Set ℝ) : Submodule ℚ ℝ)
        ≤ Cardinal.mk (V × ℚ) := Cardinal.mk_le_of_surjective hsurj
    _ = Cardinal.mk V * Cardinal.mk ℚ := by simp [Cardinal.mk_prod]
    _ ≤ c * ℵ₀ := mul_le_mul' hV mk_rat_le_aleph0
    _ = max c ℵ₀ := Cardinal.mul_eq_max hc le_rfl
    _ = c := max_eq_left hc

private lemma mk_pairs_mul_aleph0_lt {V : Submodule ℚ ℝ} (hV : Cardinal.mk V < Cardinal.continuum) :
    Cardinal.mk ((V × ℚ) × (V × ℚ)) * ℵ₀ < Cardinal.continuum := by
  set c := max ℵ₀ (Cardinal.mk V)
  have hc_inf : ℵ₀ ≤ c := le_max_left _ _
  have hc_lt : c < Cardinal.continuum := max_lt Cardinal.aleph0_lt_continuum hV
  have hVQ : Cardinal.mk (V × ℚ) ≤ c := by
    calc
      Cardinal.mk (V × ℚ) = Cardinal.mk V * Cardinal.mk ℚ := by simp [Cardinal.mk_prod]
      _ ≤ c * ℵ₀ := mul_le_mul' (le_max_right _ _) mk_rat_le_aleph0
      _ = max c ℵ₀ := Cardinal.mul_eq_max hc_inf le_rfl
      _ = c := max_eq_left hc_inf
  have hprod : Cardinal.mk ((V × ℚ) × (V × ℚ)) ≤ c := by
    calc
      Cardinal.mk ((V × ℚ) × (V × ℚ))
          = Cardinal.mk (V × ℚ) * Cardinal.mk (V × ℚ) := by simp [Cardinal.mk_prod]
      _ ≤ c * c := mul_le_mul' hVQ hVQ
      _ = max c c := Cardinal.mul_eq_max hc_inf hc_inf
      _ = c := max_self c
  calc
    Cardinal.mk ((V × ℚ) × (V × ℚ)) * ℵ₀
        ≤ c * ℵ₀ := mul_le_mul' hprod le_rfl
    _ = max c ℵ₀ := Cardinal.mul_eq_max hc_inf le_rfl
    _ = c := max_eq_left hc_inf
    _ < Cardinal.continuum := hc_lt

private lemma mk_iUnion_countable_lt {ι : Type} {F : ι → Set ℝ}
    (hcnt : ∀ i, (F i).Countable)
    (hι : Cardinal.mk ι * ℵ₀ < Cardinal.continuum) :
    Cardinal.mk (⋃ i, F i : Set ℝ) < Cardinal.continuum := by
  have hsup : (⨆ i, Cardinal.mk (F i : Set ℝ)) ≤ ℵ₀ :=
    ciSup_le' fun i => Cardinal.mk_le_aleph0_iff.mpr (hcnt i)
  calc
    Cardinal.mk (⋃ i, F i : Set ℝ)
        ≤ Cardinal.mk ι * ⨆ i, Cardinal.mk (F i : Set ℝ) := Cardinal.mk_iUnion_le F
    _ ≤ Cardinal.mk ι * ℵ₀ := mul_le_mul' le_rfl hsup
    _ < Cardinal.continuum := hι

private lemma exists_mem_diff_of_mk_lt {A B : Set ℝ}
    (h : Cardinal.mk B < Cardinal.mk A) : ∃ t ∈ A, t ∉ B := by
  by_contra hall
  push Not at hall
  have hsub : A ⊆ B := hall
  exact not_le_of_gt h (Cardinal.mk_le_mk_of_subset hsub)

private lemma exists_extend_B (S : PState) (hV : Cardinal.mk S.V < Cardinal.continuum)
    {x₀ : ℝ} (hx₀ : x₀ ∉ S.V) {M : ℝ} (hM : 0 ≤ M) :
    ∃ (t : ℝ) (S' : PState), M < t ∧ Extends S S' ∧
      S'.V = S.V ⊔ Submodule.span ℚ ({x₀} : Set ℝ) ∧ S'.N x₀ = t := by
  let Idx := (S.V × ℚ) × (S.V × ℚ)
  let badPair : Idx → Set ℝ := fun p =>
    let v₁ := p.1.1.1; let q₁ := p.1.2
    let v₂ := p.2.1.1; let q₂ := p.2.2
    if p.1 = p.2 then ∅
    else if q₁ = 0 ∧ q₂ = 0 then ∅
    else if q₁ = 0 then
      {t : ℝ | 0 < t ∧ (v₁ + phi (S.N v₁) - (v₂ + (q₂ : ℝ) * x₀)) = psi (S.N v₂) t}
    else if q₂ = 0 then
      {t : ℝ | 0 < t ∧ (v₂ + phi (S.N v₂) - (v₁ + (q₁ : ℝ) * x₀)) = psi (S.N v₁) t}
    else
      {t : ℝ | 0 < t ∧ ((v₁ + (q₁ : ℝ) * x₀) - (v₂ + (q₂ : ℝ) * x₀)) + psi (S.N v₁) t =
        psi (S.N v₂) t}
  have hcnt : ∀ p : Idx, (badPair p).Countable := by
    intro p
    dsimp only [badPair]
    split_ifs with heq h00 h10 h20
    · exact Set.countable_empty
    · exact Set.countable_empty
    · exact bad_B_case2_countable _ _
    · exact bad_B_case2_countable _ _
    · have hc0 : (p.1.1.1 + (p.1.2 : ℝ) * x₀) - (p.2.1.1 + (p.2.2 : ℝ) * x₀) ≠ 0 := by
        intro h0
        have heq' : p.1.1.1 + (p.1.2 : ℝ) * x₀ = p.2.1.1 + (p.2.2 : ℝ) * x₀ := sub_eq_zero.mp h0
        obtain ⟨hv, hq⟩ := unique_decomp hx₀ p.1.1.2 p.2.1.2 heq'
        exact heq (Prod.ext (Subtype.ext hv) hq)
      exact bad_B_case3_countable hc0 (S.N_nonneg p.1.1.2) (S.N_nonneg p.2.1.2)
  have hbad_lt : Cardinal.mk (⋃ p, badPair p : Set ℝ) < Cardinal.mk (Set.Ioi M) := by
    rw [Cardinal.mk_Ioi_real]
    exact mk_iUnion_countable_lt hcnt (mk_pairs_mul_aleph0_lt hV)
  obtain ⟨t, htM, ht_not_bad⟩ := exists_mem_diff_of_mk_lt hbad_lt
  have ht : 0 < t := lt_of_le_of_lt hM htM
  have hinj : Set.InjOn (fun x => x + phi (extN S x₀ t x))
      {x : ℝ | x ∈ S.V ⊔ Submodule.span ℚ ({x₀} : Set ℝ) ∧ 0 < x} := by
    intro z₁ hz₁ z₂ hz₂ hfeq
    obtain ⟨v₁, hv₁, q₁, rfl⟩ := (mem_sup_span_iff S.V x₀ z₁).mp hz₁.1
    obtain ⟨v₂, hv₂, q₂, rfl⟩ := (mem_sup_span_iff S.V x₀ z₂).mp hz₂.1
    by_contra hzne
    have hpne : ((⟨v₁, hv₁⟩ : S.V), q₁) ≠ ((⟨v₂, hv₂⟩ : S.V), q₂) := by
      intro hpeq
      have hv : v₁ = v₂ := congrArg (fun p => p.1.1) hpeq
      have hq : q₁ = q₂ := congrArg Prod.snd hpeq
      exact hzne (by rw [hv, hq])
    dsimp only at hfeq
    rw [extN_eq S hx₀ hv₁ q₁, extN_eq S hx₀ hv₂ q₂] at hfeq
    have hnotp : t ∉ badPair ((⟨v₁, hv₁⟩, q₁), (⟨v₂, hv₂⟩, q₂)) :=
      fun hmem => ht_not_bad (Set.mem_iUnion.mpr ⟨((⟨v₁, hv₁⟩, q₁), (⟨v₂, hv₂⟩, q₂)), hmem⟩)
    by_cases h1 : q₁ = 0 <;> by_cases h2 : q₂ = 0
    · subst h1; subst h2
      simp only [Rat.cast_zero, zero_mul, add_zero, ↓reduceIte] at hfeq hz₁ hz₂
      exact hzne (by simp [S.inj ⟨hv₁, hz₁.2⟩ ⟨hv₂, hz₂.2⟩ hfeq])
    · simp only [h1, h2, ↓reduceIte, Rat.cast_zero, zero_mul, add_zero] at hfeq
      apply hnotp
      dsimp only [badPair]
      rw [if_neg hpne]
      simp only [h1, h2, ↓reduceIte, and_false]
      exact ⟨ht, by unfold psi; linarith⟩
    · simp only [h1, h2, ↓reduceIte, Rat.cast_zero, zero_mul, add_zero] at hfeq
      apply hnotp
      dsimp only [badPair]
      rw [if_neg hpne]
      simp only [h1, h2, ↓reduceIte, false_and]
      exact ⟨ht, by unfold psi; linarith⟩
    · simp only [h1, h2, ↓reduceIte] at hfeq
      apply hnotp
      dsimp only [badPair]
      rw [if_neg hpne]
      simp only [h1, h2, ↓reduceIte, and_self]
      exact ⟨ht, by unfold psi; linarith⟩
  let S' : PState := {
    V := S.V ⊔ Submodule.span ℚ ({x₀} : Set ℝ)
    N := extN S x₀ t
    N_zero := extN_zero S hx₀
    N_pos := fun z hz hne => extN_pos S hx₀ ht hz hne
    N_neg := fun z hz => extN_neg S hx₀ hz
    N_add := fun z₁ hz₁ z₂ hz₂ => extN_add S hx₀ ht hz₁ hz₂
    inj := hinj
  }
  refine ⟨t, S', htM, ⟨le_sup_left, fun v hv => extN_agree S hx₀ hv⟩, rfl, ?_⟩
  have h := extN_eq S hx₀ S.V.zero_mem (1 : ℚ) (t := t)
  change extN S x₀ t x₀ = t
  simpa [S.N_zero, Real.sqrt_sq ht.le] using h

private lemma exists_extend_A (S : PState) (hV : Cardinal.mk S.V < Cardinal.continuum)
    {y : ℝ} (hy : 0 < y)
    (hmiss : y ∉ S.f '' {x : ℝ | x ∈ S.V ∧ 0 < x}) :
    ∃ (x₀ : ℝ) (S' : PState), 0 < x₀ ∧ x₀ ∉ S.V ∧ Extends S S' ∧
      S'.V = S.V ⊔ Submodule.span ℚ ({x₀} : Set ℝ) ∧ S'.f x₀ = y := by
  let tmax : ℝ := if y < 1 then y / (1 - y) else 1
  have htmax_pos : 0 < tmax := by
    dsimp only [tmax]
    split_ifs with hy1
    · exact div_pos hy (by linarith)
    · exact zero_lt_one
  have hphi_lt_y : ∀ t ∈ Set.Ioo 0 tmax, phi t < y := by
    intro t ⟨ht0, htt⟩
    dsimp only [tmax] at htt
    split_ifs at htt with hy1
    · unfold phi
      rw [div_lt_iff₀ (by linarith)]
      have h1 := (lt_div_iff₀ (by linarith : 0 < 1 - y)).mp htt
      linarith
    · push Not at hy1
      exact (phi_lt_one ht0.le).trans_le hy1
  let badMem : Set ℝ := {t ∈ Set.Ioo 0 tmax | y - phi t ∈ S.V}
  have hbadMem_lt : Cardinal.mk badMem < Cardinal.continuum := by
    let g : badMem → S.V := fun t => ⟨y - phi t.1, t.2.2⟩
    have hginj : Function.Injective g := by
      intro t₁ t₂ heq
      have h1 : y - phi t₁.1 = y - phi t₂.1 := congrArg Subtype.val heq
      have h2 : phi t₁.1 = phi t₂.1 := by linarith
      apply Subtype.ext
      rcases lt_trichotomy t₁.1 t₂.1 with hlt | he | hgt
      · linarith [phi_strictMono t₁.2.1.1.le hlt]
      · exact he
      · linarith [phi_strictMono t₂.2.1.1.le hgt]
    exact (Cardinal.mk_le_of_injective hginj).trans_lt hV
  let Idx := (S.V × ℚ) × (S.V × ℚ)
  let badPair : Idx → Set ℝ := fun p =>
    let v₁ := p.1.1.1; let q₁ := p.1.2
    let v₂ := p.2.1.1; let q₂ := p.2.2
    if p.1 = p.2 then ∅
    else if q₁ = 0 ∧ q₂ = 0 then ∅
    else if q₁ = 0 then
      if 0 < v₁ then
        {t : ℝ | 0 < t ∧ v₁ + phi (S.N v₁) = v₂ + (q₂ : ℝ) * (y - phi t) + psi (S.N v₂) t}
      else ∅
    else if q₂ = 0 then
      if 0 < v₂ then
        {t : ℝ | 0 < t ∧ v₂ + phi (S.N v₂) = v₁ + (q₁ : ℝ) * (y - phi t) + psi (S.N v₁) t}
      else ∅
    else
      {t : ℝ | 0 < t ∧
        v₁ + (q₁ : ℝ) * (y - phi t) + psi (S.N v₁) t =
        v₂ + (q₂ : ℝ) * (y - phi t) + psi (S.N v₂) t}
  have hcnt : ∀ p : Idx, (badPair p).Countable := by
    intro p
    dsimp only [badPair]
    split_ifs with heq h00 h10 hv1pos h20 hv2pos
    · exact Set.countable_empty
    · exact Set.countable_empty
    · have hq2 : p.2.2 ≠ 0 := fun h => h00 ⟨h10, h⟩
      have hm : p.1.1.1 + phi (S.N p.1.1.1) ≠ y :=
        fun h => hmiss ⟨p.1.1.1, ⟨p.1.1.2, hv1pos⟩, h⟩
      exact bad_A_case2_countable hq2 (S.N_nonneg p.2.1.2)
        (S.eq_zero_of_N_eq_zero p.2.1.2) hm
    · exact Set.countable_empty
    · have hm : p.2.1.1 + phi (S.N p.2.1.1) ≠ y :=
        fun h => hmiss ⟨p.2.1.1, ⟨p.2.1.2, hv2pos⟩, h⟩
      exact bad_A_case2_countable h10 (S.N_nonneg p.1.1.2)
        (S.eq_zero_of_N_eq_zero p.1.1.2) hm
    · exact Set.countable_empty
    · have hpne' : (p.1.1.1, p.1.2) ≠ (p.2.1.1, p.2.2) := by
        intro h
        rcases Prod.mk.inj h with ⟨h1, h2⟩
        exact heq (Prod.ext (Subtype.ext h1) h2)
      exact bad_A_case3_countable hy hpne' (S.N_nonneg p.1.1.2) (S.N_nonneg p.2.1.2)
        (S.eq_zero_of_N_eq_zero p.1.1.2) (S.eq_zero_of_N_eq_zero p.2.1.2)
  have hbadCol_lt : Cardinal.mk (⋃ p, badPair p : Set ℝ) < Cardinal.continuum :=
    mk_iUnion_countable_lt hcnt (mk_pairs_mul_aleph0_lt hV)
  have hbad_lt : Cardinal.mk (badMem ∪ ⋃ p, badPair p : Set ℝ) < Cardinal.mk (Set.Ioo 0 tmax) := by
    rw [Cardinal.mk_Ioo_real htmax_pos]
    calc
      Cardinal.mk (badMem ∪ ⋃ p, badPair p : Set ℝ)
          ≤ Cardinal.mk badMem + Cardinal.mk (⋃ p, badPair p : Set ℝ) := Cardinal.mk_union_le _ _
      _ < Cardinal.continuum := Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hbadMem_lt hbadCol_lt
  obtain ⟨t, htIoo, ht_not_bad⟩ := exists_mem_diff_of_mk_lt hbad_lt
  have ht : 0 < t := htIoo.1
  let x₀ : ℝ := y - phi t
  have hx₀_pos : 0 < x₀ := sub_pos.mpr (hphi_lt_y t htIoo)
  have hx₀_not_mem : x₀ ∉ S.V := fun hm => ht_not_bad (Or.inl ⟨htIoo, hm⟩)
  have ht_not_col : ∀ p : Idx, t ∉ badPair p :=
    fun p hm => ht_not_bad (Or.inr (Set.mem_iUnion.mpr ⟨p, hm⟩))
  have hinj : Set.InjOn (fun x => x + phi (extN S x₀ t x))
      {x : ℝ | x ∈ S.V ⊔ Submodule.span ℚ ({x₀} : Set ℝ) ∧ 0 < x} := by
    intro z₁ hz₁ z₂ hz₂ hfeq
    obtain ⟨v₁, hv₁, q₁, rfl⟩ := (mem_sup_span_iff S.V x₀ z₁).mp hz₁.1
    obtain ⟨v₂, hv₂, q₂, rfl⟩ := (mem_sup_span_iff S.V x₀ z₂).mp hz₂.1
    by_contra hzne
    have hpne : ((⟨v₁, hv₁⟩ : S.V), q₁) ≠ ((⟨v₂, hv₂⟩ : S.V), q₂) := by
      intro hpeq
      have hv : v₁ = v₂ := congrArg (fun p => p.1.1) hpeq
      have hq : q₁ = q₂ := congrArg Prod.snd hpeq
      exact hzne (by rw [hv, hq])
    dsimp only at hfeq
    rw [extN_eq S hx₀_not_mem hv₁ q₁, extN_eq S hx₀_not_mem hv₂ q₂] at hfeq
    have hnotp := ht_not_col ((⟨v₁, hv₁⟩, q₁), (⟨v₂, hv₂⟩, q₂))
    by_cases h1 : q₁ = 0 <;> by_cases h2 : q₂ = 0
    · subst h1; subst h2
      simp only [Rat.cast_zero, zero_mul, add_zero, ↓reduceIte] at hfeq hz₁ hz₂
      exact hzne (by simp [S.inj ⟨hv₁, hz₁.2⟩ ⟨hv₂, hz₂.2⟩ hfeq])
    · simp only [h1, h2, ↓reduceIte, Rat.cast_zero, zero_mul, add_zero] at hfeq hz₁
      apply hnotp
      dsimp only [badPair]
      rw [if_neg hpne]
      simp only [h1, h2, hz₁.2, ↓reduceIte, and_false]
      exact ⟨ht, by unfold psi; exact hfeq⟩
    · simp only [h1, h2, ↓reduceIte, Rat.cast_zero, zero_mul, add_zero] at hfeq hz₂
      apply hnotp
      dsimp only [badPair]
      rw [if_neg hpne]
      simp only [h1, h2, hz₂.2, ↓reduceIte, false_and]
      exact ⟨ht, by unfold psi; exact hfeq.symm⟩
    · simp only [h1, h2, ↓reduceIte] at hfeq
      apply hnotp
      dsimp only [badPair]
      rw [if_neg hpne]
      simp only [h1, h2, ↓reduceIte, and_self]
      exact ⟨ht, by unfold psi; exact hfeq⟩
  let S' : PState := {
    V := S.V ⊔ Submodule.span ℚ ({x₀} : Set ℝ)
    N := extN S x₀ t
    N_zero := extN_zero S hx₀_not_mem
    N_pos := fun z hz hne => extN_pos S hx₀_not_mem ht hz hne
    N_neg := fun z hz => extN_neg S hx₀_not_mem hz
    N_add := fun z₁ hz₁ z₂ hz₂ => extN_add S hx₀_not_mem ht hz₁ hz₂
    inj := hinj
  }
  refine ⟨x₀, S', hx₀_pos, hx₀_not_mem, ⟨le_sup_left, fun v hv => extN_agree S hx₀_not_mem hv⟩,
    rfl, ?_⟩
  have hNx₀ : S'.N x₀ = t := by
    have h := extN_eq S hx₀_not_mem S.V.zero_mem (1 : ℚ) (t := t)
    change extN S x₀ t x₀ = t
    simpa [S.N_zero, Real.sqrt_sq ht.le] using h
  change x₀ + phi (S'.N x₀) = y
  rw [hNx₀]
  dsimp only [x₀]
  ring

/-! ## Section 5: Directed union and transfinite recursion along a well-order of `ℝ` -/

private noncomputable def unionState {r : ℝ → ℝ → Prop} [IsWellOrder ℝ r]
    (x : ℝ) (prev : ∀ y, r y x → PState)
    (hchain : ∀ y z (hy : r y x) (hz : r z x), r y z → Extends (prev y hy) (prev z hz)) :
    PState :=
  if hne : Nonempty {y : ℝ // r y x} then
    have hdir : Directed (· ≤ ·) (fun y : {y : ℝ // r y x} => (prev y.1 y.2).V) := by
      intro a b
      rcases trichotomous_of r a.1 b.1 with hab | hab | hba
      · exact ⟨b, (hchain a.1 b.1 a.2 b.2 hab).1, le_rfl⟩
      · have : a = b := Subtype.ext hab
        subst this
        exact ⟨a, le_rfl, le_rfl⟩
      · exact ⟨a, le_rfl, (hchain b.1 a.1 b.2 a.2 hba).1⟩
    let Vu : Submodule ℚ ℝ := ⨆ y : {y : ℝ // r y x}, (prev y.1 y.2).V
    let Nu : ℝ → ℝ := fun z =>
      if h : ∃ y : {y : ℝ // r y x}, z ∈ (prev y.1 y.2).V then
        (prev h.choose.1 h.choose.2).N z
      else 0
    have hNu_agree : ∀ (y : {y : ℝ // r y x}) {z : ℝ}, z ∈ (prev y.1 y.2).V →
        Nu z = (prev y.1 y.2).N z := by
      intro y z hz
      have hex : ∃ y' : {y : ℝ // r y x}, z ∈ (prev y'.1 y'.2).V := ⟨y, hz⟩
      dsimp only [Nu]
      rw [dif_pos hex]
      set y' := hex.choose
      have hz' : z ∈ (prev y'.1 y'.2).V := hex.choose_spec
      rcases trichotomous_of r y'.1 y.1 with hlt | heq | hgt
      · exact ((hchain y'.1 y.1 y'.2 y.2 hlt).2 z hz').symm
      · have hy_eq : y' = y := Subtype.ext heq
        rw [hy_eq]
      · exact (hchain y.1 y'.1 y.2 y'.2 hgt).2 z hz
    have hmem_iff : ∀ z : ℝ, z ∈ Vu ↔ ∃ y : {y : ℝ // r y x}, z ∈ (prev y.1 y.2).V :=
      fun _ => Submodule.mem_iSup_of_directed _ hdir
    { V := Vu
      N := Nu
      N_zero := by
        obtain ⟨y₀⟩ := hne
        rw [hNu_agree y₀ (prev y₀.1 y₀.2).V.zero_mem, (prev y₀.1 y₀.2).N_zero]
      N_pos := fun v hv hv0 => by
        obtain ⟨y, hy⟩ := (hmem_iff v).mp hv
        rw [hNu_agree y hy]
        exact (prev y.1 y.2).N_pos v hy hv0
      N_neg := fun v hv => by
        obtain ⟨y, hy⟩ := (hmem_iff v).mp hv
        rw [hNu_agree y ((prev y.1 y.2).V.neg_mem hy), hNu_agree y hy]
        exact (prev y.1 y.2).N_neg v hy
      N_add := fun u hu v hv => by
        obtain ⟨y₁, hy₁⟩ := (hmem_iff u).mp hu
        obtain ⟨y₂, hy₂⟩ := (hmem_iff v).mp hv
        obtain ⟨y₃, h13, h23⟩ := hdir y₁ y₂
        have hu3 : u ∈ (prev y₃.1 y₃.2).V := h13 hy₁
        have hv3 : v ∈ (prev y₃.1 y₃.2).V := h23 hy₂
        rw [hNu_agree y₃ ((prev y₃.1 y₃.2).V.add_mem hu3 hv3),
            hNu_agree y₃ hu3, hNu_agree y₃ hv3]
        exact (prev y₃.1 y₃.2).N_add u hu3 v hv3
      inj := fun z₁ hz₁ z₂ hz₂ hfeq => by
        obtain ⟨y₁, hy₁⟩ := (hmem_iff z₁).mp hz₁.1
        obtain ⟨y₂, hy₂⟩ := (hmem_iff z₂).mp hz₂.1
        obtain ⟨y₃, h13, h23⟩ := hdir y₁ y₂
        have hz1' : z₁ ∈ (prev y₃.1 y₃.2).V := h13 hy₁
        have hz2' : z₂ ∈ (prev y₃.1 y₃.2).V := h23 hy₂
        dsimp only at hfeq
        rw [hNu_agree y₃ hz1', hNu_agree y₃ hz2'] at hfeq
        exact (prev y₃.1 y₃.2).inj ⟨hz1', hz₁.2⟩ ⟨hz2', hz₂.2⟩ hfeq }
  else
    dummyState

private lemma unionState_extends {r : ℝ → ℝ → Prop} [IsWellOrder ℝ r]
    (x : ℝ) (prev : ∀ y, r y x → PState)
    (hchain : ∀ y z (hy : r y x) (hz : r z x), r y z → Extends (prev y hy) (prev z hz))
    (y : ℝ) (hy : r y x) :
    Extends (prev y hy) (unionState x prev hchain) := by
  have hne : Nonempty {y : ℝ // r y x} := ⟨⟨y, hy⟩⟩
  unfold unionState
  rw [dif_pos hne]
  refine ⟨le_iSup (fun y : {y : ℝ // r y x} => (prev y.1 y.2).V) ⟨y, hy⟩, ?_⟩
  intro z hz
  have hex : ∃ y' : {y : ℝ // r y x}, z ∈ (prev y'.1 y'.2).V := ⟨⟨y, hy⟩, hz⟩
  dsimp only
  rw [dif_pos hex]
  have haux : ∀ y' : {y : ℝ // r y x}, z ∈ (prev y'.1 y'.2).V →
      (prev y'.1 y'.2).N z = (prev y hy).N z := by
    intro y' hz'
    rcases trichotomous_of r y'.1 y with hlt | heq | hgt
    · exact ((hchain y'.1 y y'.2 hy hlt).2 z hz').symm
    · rcases y' with ⟨a, ha⟩
      dsimp only at heq ⊢
      subst heq
      rfl
    · exact (hchain y y'.1 hy y'.2 hgt).2 z hz
  exact haux hex.choose hex.choose_spec

private lemma unionState_card_le {r : ℝ → ℝ → Prop} [IsWellOrder ℝ r]
    (x : ℝ) (prev : ∀ y, r y x → PState)
    (hchain : ∀ y z (hy : r y x) (hz : r z x), r y z → Extends (prev y hy) (prev z hz))
    (hcard : ∀ y (hy : r y x),
      Cardinal.mk (prev y hy).V ≤ max ℵ₀ (Cardinal.mk {z : ℝ // r z y})) :
    Cardinal.mk (unionState x prev hchain).V ≤ max ℵ₀ (Cardinal.mk {z : ℝ // r z x}) := by
  set bx := max ℵ₀ (Cardinal.mk {z : ℝ // r z x})
  have hbx_inf : ℵ₀ ≤ bx := le_max_left _ _
  by_cases hne : Nonempty {y : ℝ // r y x}
  · unfold unionState
    rw [dif_pos hne]
    dsimp only
    have hdir : Directed (· ≤ ·) (fun y : {y : ℝ // r y x} => (prev y.1 y.2).V) := by
      intro a b
      rcases trichotomous_of r a.1 b.1 with hab | hab | hba
      · exact ⟨b, (hchain a.1 b.1 a.2 b.2 hab).1, le_rfl⟩
      · have : a = b := Subtype.ext hab
        subst this
        exact ⟨a, le_rfl, le_rfl⟩
      · exact ⟨a, le_rfl, (hchain b.1 a.1 b.2 a.2 hba).1⟩
    have hset : ((⨆ y : {y : ℝ // r y x}, (prev y.1 y.2).V : Submodule ℚ ℝ) : Set ℝ) =
        ⋃ y : {y : ℝ // r y x}, ((prev y.1 y.2).V : Set ℝ) := by
      ext z
      simp [Submodule.mem_iSup_of_directed _ hdir]
    have hmk_eq :
        Cardinal.mk (⨆ y : {y : ℝ // r y x}, (prev y.1 y.2).V : Submodule ℚ ℝ) =
          Cardinal.mk (⋃ y : {y : ℝ // r y x}, ((prev y.1 y.2).V : Set ℝ) : Set ℝ) := by
      rw [← hset]
      rfl
    rw [hmk_eq]
    have hsup : (⨆ y : {y : ℝ // r y x}, Cardinal.mk ((prev y.1 y.2).V : Set ℝ)) ≤ bx := by
      apply ciSup_le'
      intro y
      have hinj : Function.Injective (fun z : {z : ℝ // r z y.1} =>
          (⟨z.1, trans_of r z.2 y.2⟩ : {z : ℝ // r z x})) := by
        intro a b h
        exact Subtype.ext (by simpa using congrArg Subtype.val h)
      have hle : Cardinal.mk {z : ℝ // r z y.1} ≤ Cardinal.mk {z : ℝ // r z x} :=
        Cardinal.mk_le_of_injective hinj
      exact (hcard y.1 y.2).trans (max_le_max_left _ hle)
    calc
      Cardinal.mk (⋃ y : {y : ℝ // r y x}, ((prev y.1 y.2).V : Set ℝ) : Set ℝ)
          ≤ Cardinal.mk {y : ℝ // r y x} *
              ⨆ y : {y : ℝ // r y x}, Cardinal.mk ((prev y.1 y.2).V : Set ℝ) :=
        Cardinal.mk_iUnion_le _
      _ ≤ bx * bx := mul_le_mul' (le_max_right _ _) hsup
      _ = max bx bx := Cardinal.mul_eq_max hbx_inf hbx_inf
      _ = bx := max_self bx
  · unfold unionState
    rw [dif_neg hne]
    dsimp only [dummyState]
    have hsub : Subsingleton (⊥ : Submodule ℚ ℝ) := inferInstance
    exact (Cardinal.mk_le_aleph0).trans hbx_inf

/-! ## Section 6: Single transfinite step bundling domain, codomain, and limsup witness -/

private lemma exists_full_step (S₀ : PState) (x : ℝ) {c : Cardinal.{0}}
    (hc_inf : ℵ₀ ≤ c) (hc_lt : c < Cardinal.continuum) (hV₀ : Cardinal.mk S₀.V ≤ c) :
    ∃ S : PState, Extends S₀ S ∧ Cardinal.mk S.V ≤ c ∧
      x ∈ S.V ∧
      (0 < x → ∃ w ∈ S.V, 0 < w ∧ S.f w = x) ∧
      (0 < x → ∃ z ∈ S.V, 0 < z ∧ z < x ∧ 1 / (1 + x) < S.f z) := by
  -- Step 1: ensure x ∈ S₁.V
  have hstep1 : ∃ S₁ : PState, Extends S₀ S₁ ∧ Cardinal.mk S₁.V ≤ c ∧ x ∈ S₁.V := by
    by_cases hx : x ∈ S₀.V
    · exact ⟨S₀, Extends.refl S₀, hV₀, hx⟩
    · obtain ⟨_, S₁, _, hext, hV1eq, _⟩ :=
        exists_extend_B S₀ (hV₀.trans_lt hc_lt) hx le_rfl
      refine ⟨S₁, hext, ?_, ?_⟩
      · rw [hV1eq]; exact mk_sup_span_le S₀.V x hc_inf hV₀
      · rw [hV1eq]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)
  obtain ⟨S₁, hext01, hV₁, hx1⟩ := hstep1
  -- Step 2: if 0 < x, ensure x ∈ S₂.f '' (S₂.V ∩ (0, ∞))
  have hstep2 : ∃ S₂ : PState, Extends S₁ S₂ ∧ Cardinal.mk S₂.V ≤ c ∧
      (0 < x → ∃ w ∈ S₂.V, 0 < w ∧ S₂.f w = x) := by
    by_cases hpos : 0 < x
    · by_cases hhit : x ∈ S₁.f '' {w : ℝ | w ∈ S₁.V ∧ 0 < w}
      · rcases hhit with ⟨w, ⟨hwV, hwpos⟩, hfw⟩
        exact ⟨S₁, Extends.refl S₁, hV₁, fun _ => ⟨w, hwV, hwpos, hfw⟩⟩
      · obtain ⟨w, S₂, hwpos, _, hext12, hV2eq, hfw⟩ :=
          exists_extend_A S₁ (hV₁.trans_lt hc_lt) hpos hhit
        refine ⟨S₂, hext12, ?_, fun _ => ⟨w, ?_, hwpos, hfw⟩⟩
        · rw [hV2eq]; exact mk_sup_span_le S₁.V w hc_inf hV₁
        · rw [hV2eq]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)
    · exact ⟨S₁, Extends.refl S₁, hV₁, fun h => False.elim (hpos h)⟩
  obtain ⟨S₂, hext12, hV₂, hsurj2⟩ := hstep2
  -- Step 3: if 0 < x, ensure ∃ z ∈ S₃.V ∩ (0, x) with 1 / (1 + x) < S₃.f z
  have hstep3 : ∃ S₃ : PState, Extends S₂ S₃ ∧ Cardinal.mk S₃.V ≤ c ∧
      (0 < x → ∃ z ∈ S₃.V, 0 < z ∧ z < x ∧ 1 / (1 + x) < S₃.f z) := by
    by_cases hpos : 0 < x
    · have hlt : Cardinal.mk (S₂.V : Set ℝ) < Cardinal.mk (Set.Ioo (0 : ℝ) x) := by
        rw [Cardinal.mk_Ioo_real hpos]
        exact hV₂.trans_lt hc_lt
      obtain ⟨z, ⟨hz0, hzx⟩, hz_not_mem⟩ := exists_mem_diff_of_mk_lt hlt
      obtain ⟨t, S₃, ht_gt, hext23, hV3eq, hNz⟩ :=
        exists_extend_B S₂ (hV₂.trans_lt hc_lt) hz_not_mem (by positivity : (0 : ℝ) ≤ 1 / x)
      refine ⟨S₃, hext23, ?_, fun _ => ⟨z, ?_, hz0, hzx, ?_⟩⟩
      · rw [hV3eq]; exact mk_sup_span_le S₂.V z hc_inf hV₂
      · rw [hV3eq]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self z)
      · have hphi_gt : 1 / (1 + x) < phi t := by
          have h1 : phi (1 / x) = 1 / (1 + x) := by
            unfold phi
            field_simp [hpos.ne']
            ring
          rw [← h1]
          exact phi_strictMono (by positivity) ht_gt
        change 1 / (1 + x) < z + phi (S₃.N z)
        rw [hNz]
        linarith
    · exact ⟨S₂, Extends.refl S₂, hV₂, fun h => False.elim (hpos h)⟩
  obtain ⟨S₃, hext23, hV₃, hlim3⟩ := hstep3
  refine ⟨S₃, hext01.trans (hext12.trans hext23), hV₃,
    hext23.1 (hext12.1 hx1), ?_, hlim3⟩
  intro hpos
  obtain ⟨w, hwV, hwpos, hfw⟩ := hsurj2 hpos
  refine ⟨w, hext23.1 hwV, hwpos, ?_⟩
  change w + phi (S₃.N w) = x
  rw [hext23.2 w hwV]
  exact hfw

/-! ## Section 7: Final assembly of the subadditive bijection and limit proofs -/

private lemma main_proof :
    ∃ f : ℝ → ℝ, Set.BijOn f (Set.Ioi 0) (Set.Ioi 0) ∧
      (∀ x y : ℝ, 0 < x → 0 < y → f (x + y) ≤ f x + f y) ∧
      liminf (fun x => (f x : EReal)) (𝓝[>] 0) = 0 ∧
      limsup (fun x => (f x : EReal)) (𝓝[>] 0) = 1 := by
  obtain ⟨r, hwo, hr⟩ := Cardinal.exists_ord_eq ℝ
  have : IsWellOrder ℝ r := hwo
  let bound : ℝ → Cardinal.{0} := fun x => max ℵ₀ (Cardinal.mk {y : ℝ // r y x})
  have hbound_lt : ∀ x : ℝ, bound x < Cardinal.continuum := by
    intro x
    apply max_lt Cardinal.aleph0_lt_continuum
    rw [← Cardinal.mk_real, ← Ordinal.card_typein (r := r) x]
    exact Cardinal.card_typein_lt x hr
  let Good : ∀ x : ℝ, (∀ y, r y x → PState) → Prop := fun x prev =>
    (∀ y z (hy : r y x) (hz : r z x), r y z → Extends (prev y hy) (prev z hz)) ∧
    (∀ y (hy : r y x), Cardinal.mk (prev y hy).V ≤ bound y)
  let mkNext : ∀ x : ℝ, (∀ y, r y x → PState) → PState := fun x prev =>
    if h : Good x prev then
      let S₀ := unionState x prev h.1
      have hcard₀ : Cardinal.mk S₀.V ≤ bound x := unionState_card_le x prev h.1 h.2
      (exists_full_step S₀ x (le_max_left _ _) (hbound_lt x) hcard₀).choose
    else dummyState
  have hwf : WellFounded r := IsWellFounded.wf
  let S : ℝ → PState := WellFounded.fix hwf mkNext
  have hS_eq : ∀ x : ℝ, S x = mkNext x (fun y _ => S y) :=
    fun x => WellFounded.fix_eq hwf mkNext x
  have hinv : ∀ x : ℝ,
      (∀ y, r y x → Extends (S y) (S x)) ∧
      Cardinal.mk (S x).V ≤ bound x ∧
      x ∈ (S x).V ∧
      (0 < x → ∃ w ∈ (S x).V, 0 < w ∧ (S x).f w = x) ∧
      (0 < x → ∃ z ∈ (S x).V, 0 < z ∧ z < x ∧ 1 / (1 + x) < (S x).f z) := by
    intro x
    induction x using hwf.induction with
    | h a ih =>
    have hgood : Good a (fun y _ => S y) := by
      refine ⟨?_, ?_⟩
      · intro y z _ hz hyz
        exact (ih z hz).1 y hyz
      · intro y hy
        exact (ih y hy).2.1
    have hSa : S a = (exists_full_step (unionState a (fun y _ => S y) hgood.1) a
        (le_max_left _ _) (hbound_lt a) (unionState_card_le a _ hgood.1 hgood.2)).choose := by
      rw [hS_eq a]
      dsimp only [mkNext]
      rw [dif_pos hgood]
    have hspec := (exists_full_step (unionState a (fun y _ => S y) hgood.1) a
      (le_max_left _ _) (hbound_lt a) (unionState_card_le a _ hgood.1 hgood.2)).choose_spec
    rw [← hSa] at hspec
    rcases hspec with ⟨hext_u, hcard_a, hmem_a, hsurj_a, hlim_a⟩
    refine ⟨?_, hcard_a, hmem_a, hsurj_a, hlim_a⟩
    intro y hya
    exact (unionState_extends a (fun y _ => S y) hgood.1 y hya).trans hext_u
  -- Global norm and function
  let Nall : ℝ → ℝ := fun x => (S x).N x
  let f : ℝ → ℝ := fun x => x + phi (Nall x)
  have hagree : ∀ x a : ℝ, x ∈ (S a).V → Nall x = (S a).N x := by
    intro x a hxa
    dsimp only [Nall]
    rcases trichotomous_of r x a with hlt | heq | hgt
    · exact ((hinv a).1 x hlt).2 x (hinv x).2.2.1 |>.symm
    · rw [heq]
    · exact ((hinv x).1 a hgt).2 x hxa
  have hf_agree : ∀ x a : ℝ, x ∈ (S a).V → f x = (S a).f x := by
    intro x a hxa
    change x + phi (Nall x) = x + phi ((S a).N x)
    rw [hagree x a hxa]
  have hNall_nonneg : ∀ x : ℝ, 0 ≤ Nall x :=
    fun x => (S x).N_nonneg (hinv x).2.2.1
  have hNall_pos : ∀ x : ℝ, x ≠ 0 → 0 < Nall x :=
    fun x hx => (S x).N_pos x (hinv x).2.2.1 hx
  have hNall_subadd : ∀ x y : ℝ, Nall (x + y) ≤ Nall x + Nall y := by
    intro x y
    rcases trichotomous_of r x y with hlt | heq | hgt
    · have hx : x ∈ (S y).V := ((hinv y).1 x hlt).1 (hinv x).2.2.1
      have hy : y ∈ (S y).V := (hinv y).2.2.1
      have hxy : x + y ∈ (S y).V := (S y).V.add_mem hx hy
      rw [hagree (x + y) y hxy, hagree x y hx, hagree y y hy]
      exact (S y).N_add x hx y hy
    · subst heq
      have hx : x ∈ (S x).V := (hinv x).2.2.1
      have hxx : x + x ∈ (S x).V := (S x).V.add_mem hx hx
      rw [hagree (x + x) x hxx, hagree x x hx]
      exact (S x).N_add x hx x hx
    · have hy : y ∈ (S x).V := ((hinv x).1 y hgt).1 (hinv y).2.2.1
      have hx : x ∈ (S x).V := (hinv x).2.2.1
      have hxy : x + y ∈ (S x).V := (S x).V.add_mem hx hy
      rw [hagree (x + y) x hxy, hagree x x hx, hagree y x hy]
      exact (S x).N_add x hx y hy
  -- Bijection on (0, ∞)
  have hbij : Set.BijOn f (Set.Ioi 0) (Set.Ioi 0) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      show 0 < x + phi (Nall x)
      have hp := phi_nonneg (hNall_nonneg x)
      linarith [Set.mem_Ioi.mp hx]
    · intro x hx y hy hfeq
      have hxpos : 0 < x := hx
      have hypos : 0 < y := hy
      rcases trichotomous_of r x y with hlt | heq | hgt
      · have hxV : x ∈ (S y).V := ((hinv y).1 x hlt).1 (hinv x).2.2.1
        have hyV : y ∈ (S y).V := (hinv y).2.2.1
        rw [hf_agree x y hxV, hf_agree y y hyV] at hfeq
        exact (S y).inj ⟨hxV, hxpos⟩ ⟨hyV, hypos⟩ hfeq
      · exact heq
      · have hyV : y ∈ (S x).V := ((hinv x).1 y hgt).1 (hinv y).2.2.1
        have hxV : x ∈ (S x).V := (hinv x).2.2.1
        rw [hf_agree x x hxV, hf_agree y x hyV] at hfeq
        exact (S x).inj ⟨hxV, hxpos⟩ ⟨hyV, hypos⟩ hfeq
    · intro y hy
      obtain ⟨w, hwV, hwpos, hfw⟩ := (hinv y).2.2.2.1 hy
      exact ⟨w, hwpos, (hf_agree w y hwV).trans hfw⟩
  -- Subadditivity on (0, ∞)
  have hsubadd : ∀ x y : ℝ, 0 < x → 0 < y → f (x + y) ≤ f x + f y := by
    intro x y _ _
    dsimp only [f]
    have hphi := phi_subadd (hNall_nonneg x) (hNall_nonneg y) (hNall_nonneg (x + y))
      (hNall_subadd x y)
    linarith
  -- Helper: f x > x and f x < x + 1 for x > 0
  have hf_gt : ∀ x : ℝ, 0 < x → x < f x := by
    intro x hx
    dsimp only [f]
    linarith [phi_pos (hNall_pos x hx.ne')]
  have hf_lt : ∀ x : ℝ, 0 < x → f x < x + 1 := by
    intro x _
    dsimp only [f]
    linarith [phi_lt_one (hNall_nonneg x)]
  -- liminf = 0
  have hliminf : liminf (fun x => (f x : EReal)) (𝓝[>] 0) = 0 := by
    apply le_antisymm
    · -- liminf ≤ 0: show liminf ≤ (ε : EReal) for every ε > 0
      by_contra hgt
      push Not at hgt
      -- Find real ε > 0 with (ε : EReal) < liminf
      have hex_eps : ∃ ε : ℝ, 0 < ε ∧ (ε : EReal) < liminf (fun x => (f x : EReal)) (𝓝[>] 0) := by
        cases hli : liminf (fun x => (f x : EReal)) (𝓝[>] 0) with
        | bot => rw [hli] at hgt; exact False.elim (not_lt_bot hgt)
        | top => exact ⟨1, zero_lt_one, EReal.coe_lt_top 1⟩
        | coe a =>
          rw [hli] at hgt
          have ha : 0 < a := EReal.coe_pos.mp hgt
          exact ⟨a / 2, by positivity, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
      obtain ⟨ε, hεpos, hεlt⟩ := hex_eps
      have hfreq : ∃ᶠ x in 𝓝[>] 0, (f x : EReal) ≤ (ε : EReal) := by
        rw [frequently_nhdsWithin_iff, Filter.Frequently, Metric.eventually_nhds_iff]
        push Not
        intro δ hδ
        let m := min δ ε
        have hmpos : 0 < m := lt_min hδ hεpos
        obtain ⟨w, hwpos, hfw⟩ := hbij.2.2 (Set.mem_Ioi.mpr (by positivity : (0 : ℝ) < m / 2))
        have hwm : w < m / 2 := by
          have := hf_gt w hwpos
          linarith
        refine ⟨w, ?_, ?_, hwpos⟩
        · rw [Real.dist_eq, sub_zero, abs_of_pos hwpos]
          have : m ≤ δ := min_le_left δ ε
          linarith
        · exact EReal.coe_le_coe_iff.mpr (by
            have : m ≤ ε := min_le_right δ ε
            linarith)
      have hle : liminf (fun x => (f x : EReal)) (𝓝[>] 0) ≤ (ε : EReal) :=
        Filter.liminf_le_of_frequently_le hfreq
      exact not_le_of_gt hεlt hle
    · -- 0 ≤ liminf
      apply Filter.le_liminf_of_le (by isBoundedDefault)
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact EReal.coe_nonneg.mpr (lt_trans hx (hf_gt x hx)).le
  -- limsup = 1
  have hlimsup : limsup (fun x => (f x : EReal)) (𝓝[>] 0) = 1 := by
    apply le_antisymm
    · -- limsup ≤ 1
      by_contra hgt
      push Not at hgt
      have hex_eps : ∃ ε : ℝ, 0 < ε ∧ ((1 + ε : ℝ) : EReal) <
          limsup (fun x => (f x : EReal)) (𝓝[>] 0) := by
        cases hls : limsup (fun x => (f x : EReal)) (𝓝[>] 0) with
        | bot => rw [hls] at hgt; exact False.elim (not_lt_bot hgt)
        | top => exact ⟨1, zero_lt_one, EReal.coe_lt_top (1 + 1)⟩
        | coe a =>
          rw [hls] at hgt
          have ha : (1 : ℝ) < a := by exact_mod_cast hgt
          exact ⟨(a - 1) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
      obtain ⟨ε, hεpos, hεlt⟩ := hex_eps
      have hev : ∀ᶠ x in 𝓝[>] 0, (f x : EReal) ≤ ((1 + ε : ℝ) : EReal) := by
        filter_upwards [Ioo_mem_nhdsGT hεpos] with x ⟨hx0, hxε⟩
        exact EReal.coe_le_coe_iff.mpr (by linarith [hf_lt x hx0])
      have hle : limsup (fun x => (f x : EReal)) (𝓝[>] 0) ≤ ((1 + ε : ℝ) : EReal) :=
        Filter.limsup_le_of_le (by isBoundedDefault) hev
      exact not_le_of_gt hεlt hle
    · -- 1 ≤ limsup
      by_contra hlt
      push Not at hlt
      have hex_eps : ∃ ε : ℝ, 0 < ε ∧
          limsup (fun x => (f x : EReal)) (𝓝[>] 0) < ((1 / (1 + ε) : ℝ) : EReal) := by
        cases hls : limsup (fun x => (f x : EReal)) (𝓝[>] 0) with
        | top => rw [hls] at hlt; exact False.elim (not_top_lt hlt)
        | bot => exact ⟨1, zero_lt_one, EReal.bot_lt_coe _⟩
        | coe a =>
          rw [hls] at hlt
          have ha : a < 1 := by exact_mod_cast hlt
          by_cases ha0 : a ≤ 0
          · refine ⟨1, zero_lt_one, EReal.coe_lt_coe_iff.mpr ?_⟩
            linarith
          · push Not at ha0
            let ε := (1 - a) / (2 * a)
            have hεpos : 0 < ε := div_pos (by linarith) (by positivity)
            refine ⟨ε, hεpos, EReal.coe_lt_coe_iff.mpr ?_⟩
            rw [lt_div_iff₀ (by positivity)]
            have : 1 + ε = (1 + a) / (2 * a) := by
              dsimp only [ε]
              field_simp [ha0.ne']
              ring
            rw [this]
            have : a * ((1 + a) / (2 * a)) = (1 + a) / 2 := by
              field_simp [ha0.ne']
            linarith
      obtain ⟨ε, hεpos, hεgt⟩ := hex_eps
      have hfreq : ∃ᶠ x in 𝓝[>] 0, ((1 / (1 + ε) : ℝ) : EReal) ≤ (f x : EReal) := by
        rw [frequently_nhdsWithin_iff, Filter.Frequently, Metric.eventually_nhds_iff]
        push Not
        intro δ hδ
        let m := min δ ε
        have hmpos : 0 < m := lt_min hδ hεpos
        obtain ⟨z, hzV, hz0, hzm, hfz⟩ := (hinv m).2.2.2.2 hmpos
        refine ⟨z, ?_, ?_, hz0⟩
        · rw [Real.dist_eq, sub_zero, abs_of_pos hz0]
          exact lt_of_lt_of_le hzm (min_le_left δ ε)
        · rw [hf_agree z m hzV]
          apply EReal.coe_le_coe_iff.mpr
          have h1 : 1 / (1 + ε) ≤ 1 / (1 + m) :=
            one_div_le_one_div_of_le (by positivity) (by linarith [min_le_right δ ε])
          linarith
      have hge : ((1 / (1 + ε) : ℝ) : EReal) ≤ limsup (fun x => (f x : EReal)) (𝓝[>] 0) :=
        Filter.le_limsup_of_frequently_le hfreq
      exact not_le_of_gt hεgt hge
  exact ⟨f, hbij, hsubadd, hliminf, hlimsup⟩

end MO304255Proof

theorem OMA.solution : type_of% @OMA.S_mo_304255.main := MO304255Proof.main_proof
