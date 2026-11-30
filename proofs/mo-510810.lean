import OMAStatements.S_mo_510810

namespace MO510810Proof

open OMA.S_mo_510810

abbrev State (m : ℕ) := ZMod m × ZMod m × ZMod m

def mkState (m a b c : ℕ) : State m := ((a : ZMod m), (b : ZMod m), (c : ZMod m))

def Reaches (m : ℕ) (x y : State m) : Prop :=
  ∃ k : ℕ, (step m)^[k] x = y

theorem Reaches.refl {m : ℕ} (x : State m) : Reaches m x x :=
  ⟨0, rfl⟩

theorem Reaches.trans {m : ℕ} {x y z : State m}
    (h1 : Reaches m x y) (h2 : Reaches m y z) : Reaches m x z := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  exact ⟨k2 + k1, by rw [Function.iterate_add_apply, hk1, hk2]⟩

theorem Reaches.of_step {m : ℕ} (x : State m) : Reaches m x (step m x) :=
  ⟨1, rfl⟩

theorem Reaches.of_step_eq {m : ℕ} {x y : State m} (h : step m x = y) : Reaches m x y :=
  ⟨1, by simpa using h⟩

def stepInv (m : ℕ) (t : State m) : State m :=
  if marked m t.1.val t.2.1.val then (t.2.2, t.1, t.2.1)
  else (t.2.2 - 1, t.1, t.2.1)

theorem step_leftInverse (m : ℕ) : Function.LeftInverse (stepInv m) (step m) := by
  intro ⟨a, b, c⟩
  simp only [step, stepInv]
  split_ifs <;> simp

theorem step_rightInverse (m : ℕ) : Function.RightInverse (stepInv m) (step m) := by
  intro ⟨a, b, c⟩
  simp only [step, stepInv]
  split_ifs <;> simp

theorem step_bijective (m : ℕ) : Function.Bijective (step m) :=
  ⟨(step_leftInverse m).injective, (step_rightInverse m).surjective⟩

noncomputable def stepPerm (m : ℕ) : Equiv.Perm (State m) :=
  Equiv.ofBijective (step m) (step_bijective m)

theorem stepPerm_iterate (m k : ℕ) (x : State m) :
    ((stepPerm m) ^ k) x = (step m)^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, Function.iterate_succ_apply']
    rfl

theorem Reaches.symm {m : ℕ} (hm : 1 ≤ m) {x y : State m} (h : Reaches m x y) :
    Reaches m y x := by
  have : NeZero m := ⟨by omega⟩
  rcases h with ⟨k, rfl⟩
  have hfin : IsOfFinOrder (stepPerm m) := isOfFinOrder_of_finite (stepPerm m)
  obtain ⟨N, hNpos, hN⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  let r := k % N
  have hr : r < N := Nat.mod_lt k hNpos
  refine ⟨N - r, ?_⟩
  rw [← Function.iterate_add_apply, ← stepPerm_iterate]
  have hpow : (stepPerm m) ^ (N - r + k) = 1 := by
    have hdiv : N ∣ N - r + k := by
      have h1 : k = N * (k / N) + r := (Nat.div_add_mod k N).symm
      refine ⟨k / N + 1, ?_⟩
      rw [Nat.mul_add, mul_one]
      omega
    rcases hdiv with ⟨q, hq⟩
    rw [hq, pow_mul, hN, one_pow]
  rw [hpow]
  rfl

/-- Master finite-bijection reduction: if every state reaches `Σ` (states with `a = 0`),
every state in `Σ` reaches `Λ` (states `(0, 0, c)`), and `(0, 0, 0)` reaches all of `Λ`,
then `(0, 0, 0)` reaches every state. -/
theorem reaches_all_of_sections {m : ℕ} (hm : 1 ≤ m)
    (hA : ∀ x : State m, ∃ b c : ℕ, b < m ∧ c < m ∧ Reaches m x (mkState m 0 b c))
    (hB : ∀ b c : ℕ, b < m → c < m → ∃ c' : ℕ, c' < m ∧
      Reaches m (mkState m 0 b c) (mkState m 0 0 c'))
    (hC : ∀ c : ℕ, c < m → Reaches m (mkState m 0 0 0) (mkState m 0 0 c)) :
    ∀ x : State m, Reaches m (0, 0, 0) x := by
  intro x
  obtain ⟨b, c, hb, hc, h1⟩ := hA x
  obtain ⟨c', hc', h2⟩ := hB b c hb hc
  have h3 : Reaches m (mkState m 0 0 0) (mkState m 0 0 c') := hC c' hc'
  have h0 : mkState m 0 0 0 = (0, 0, 0) := by simp [mkState]
  rw [← h0]
  exact h3.trans ((h1.trans h2).symm hm)

/-! ### Basic `mkState` Step Helpers -/

theorem mkState_eq_of_val {m : ℕ} (hm : 1 ≤ m) (x : State m) :
    mkState m x.1.val x.2.1.val x.2.2.val = x := by
  have : NeZero m := ⟨by omega⟩
  rcases x with ⟨a, b, c⟩
  simp [mkState]

theorem zmod_val_natCast_lt {m a : ℕ} (ha : a < m) : ((a : ZMod m).val) = a := by
  have : NeZero m := ⟨by omega⟩
  exact ZMod.val_natCast_of_lt ha

theorem mkState_add_one {m a : ℕ} :
    ((a : ZMod m) + 1) = (((a + 1 : ℕ) : ZMod m)) := by
  push_cast; rfl

theorem mkState_wrap {m : ℕ} (hm : 1 ≤ m) :
    (((m - 1 : ℕ) : ZMod m) + 1) = ((0 : ℕ) : ZMod m) := by
  have h : (m - 1 : ℕ) + 1 = m := by omega
  rw [mkState_add_one, h, ZMod.natCast_self, Nat.cast_zero]

theorem step_mkState_marked {m : ℕ} (a : ℕ) {b c : ℕ} (hb : b < m) (hc : c < m)
    (hmk : marked m b c) :
    step m (mkState m a b c) = mkState m b c a := by
  simp only [step, mkState, zmod_val_natCast_lt hb, zmod_val_natCast_lt hc, if_pos hmk]

theorem step_mkState_unmarked {m : ℕ} (a : ℕ) {b c : ℕ} (hb : b < m) (hc : c < m)
    (hmk : ¬ marked m b c) :
    step m (mkState m a b c) = mkState m b c (a + 1) := by
  simp only [step, mkState, zmod_val_natCast_lt hb, zmod_val_natCast_lt hc, if_neg hmk,
    mkState_add_one]

theorem step_mkState_unmarked_wrap {m b c : ℕ} (hm : 1 ≤ m) (hb : b < m) (hc : c < m)
    (hmk : ¬ marked m b c) :
    step m (mkState m (m - 1) b c) = mkState m b c 0 := by
  simp only [step, mkState, zmod_val_natCast_lt hb, zmod_val_natCast_lt hc, if_neg hmk,
    mkState_wrap hm]

theorem step_mkState_exists {m : ℕ} (a b c : ℕ) (hm : 1 ≤ m)
    (ha : a < m) (hb : b < m) (hc : c < m) :
    ∃ a' : ℕ, a' < m ∧ step m (mkState m a b c) = mkState m b c a' := by
  by_cases hmk : marked m b c
  · exact ⟨a, ha, step_mkState_marked a hb hc hmk⟩
  · by_cases ham : a + 1 < m
    · exact ⟨a + 1, ham, step_mkState_unmarked a hb hc hmk⟩
    · have hae : a = m - 1 := by omega
      subst hae
      exact ⟨0, by omega, step_mkState_unmarked_wrap hm hb hc hmk⟩

/-! ### Phase (A): Every state reaches `a = 0` for all `m ≥ 2` -/

theorem reaches_a0_of_b0 {m a c : ℕ} (hm : 1 ≤ m) (ha : a < m) (hc : c < m) :
    ∃ b' c' : ℕ, b' < m ∧ c' < m ∧ Reaches m (mkState m a 0 c) (mkState m 0 b' c') := by
  obtain ⟨a', ha', hs⟩ := step_mkState_exists a 0 c hm ha (by omega) hc
  exact ⟨c, a', hc, ha', Reaches.of_step_eq hs⟩

theorem reaches_a0_of_c0 {m a b : ℕ} (hm : 1 ≤ m) (ha : a < m) (hb : b < m) :
    ∃ b' c' : ℕ, b' < m ∧ c' < m ∧ Reaches m (mkState m a b 0) (mkState m 0 b' c') := by
  obtain ⟨a', ha', hs1⟩ := step_mkState_exists a b 0 hm ha hb (by omega)
  obtain ⟨b', c', hb', hc', h2⟩ := reaches_a0_of_b0 hm hb ha'
  exact ⟨b', c', hb', hc', (Reaches.of_step_eq hs1).trans h2⟩

theorem not_marked_three_cycle {m a b c : ℕ} (hm : 2 ≤ m)
    (ha : a < m) (hb : b < m) (hc : c < m) :
    ¬ (marked m b c ∧ marked m c a ∧ marked m a b) := by
  rintro ⟨h1, h2, h3⟩
  unfold marked at h1 h2 h3
  split_ifs at h1 h2 h3 <;> omega

theorem reaches_a0_nat {m : ℕ} (hm : 2 ≤ m) :
    ∀ d a b c : ℕ, a < m → b < m → c < m → 3 * m - (a + b + c) ≤ d →
      ∃ b' c' : ℕ, b' < m ∧ c' < m ∧ Reaches m (mkState m a b c) (mkState m 0 b' c') := by
  intro d
  induction d with
  | zero => intro a b c ha hb hc hd; omega
  | succ d ih =>
    intro a b c ha hb hc hd
    by_cases ha0 : a = 0
    · subst ha0; exact ⟨b, c, hb, hc, Reaches.refl _⟩
    by_cases hb0 : b = 0
    · subst hb0; exact reaches_a0_of_b0 (by omega) ha hc
    by_cases hc0 : c = 0
    · subst hc0; exact reaches_a0_of_c0 (by omega) ha hb
    have hnot3 := not_marked_three_cycle hm ha hb hc
    -- Step 1: (a, b, c) -> (b, c, a')
    by_cases h1 : marked m b c
    · have hs1 := Reaches.of_step_eq (step_mkState_marked a hb hc h1)
      -- Step 2: (b, c, a) -> (c, a, b')
      by_cases h2 : marked m c a
      · have hs2 := Reaches.of_step_eq (step_mkState_marked b hc ha h2)
        have h3 : ¬ marked m a b := fun h3 => hnot3 ⟨h1, h2, h3⟩
        by_cases hcm : c + 1 < m
        · have hs3 := Reaches.of_step_eq (step_mkState_unmarked c ha hb h3)
          obtain ⟨b', c', hb', hc', hr⟩ := ih a b (c + 1) ha hb hcm (by omega)
          exact ⟨b', c', hb', hc', ((hs1.trans hs2).trans hs3).trans hr⟩
        · have hce : c = m - 1 := by omega
          subst hce
          have hs3 := Reaches.of_step_eq (step_mkState_unmarked_wrap (by omega) ha hb h3)
          obtain ⟨b', c', hb', hc', hr⟩ := reaches_a0_of_c0 (by omega) ha hb
          exact ⟨b', c', hb', hc', ((hs1.trans hs2).trans hs3).trans hr⟩
      · by_cases hbm : b + 1 < m
        · have hs2 := Reaches.of_step_eq (step_mkState_unmarked b hc ha h2)
          by_cases h3 : marked m a (b + 1)
          · have hs3 := Reaches.of_step_eq (step_mkState_marked c ha hbm h3)
            obtain ⟨b', c', hb', hc', hr⟩ := ih a (b + 1) c ha hbm hc (by omega)
            exact ⟨b', c', hb', hc', ((hs1.trans hs2).trans hs3).trans hr⟩
          · by_cases hcm : c + 1 < m
            · have hs3 := Reaches.of_step_eq (step_mkState_unmarked c ha hbm h3)
              obtain ⟨b', c', hb', hc', hr⟩ := ih a (b + 1) (c + 1) ha hbm hcm (by omega)
              exact ⟨b', c', hb', hc', ((hs1.trans hs2).trans hs3).trans hr⟩
            · have hce : c = m - 1 := by omega
              subst hce
              have hs3 := Reaches.of_step_eq (step_mkState_unmarked_wrap (by omega) ha hbm h3)
              obtain ⟨b', c', hb', hc', hr⟩ := reaches_a0_of_c0 (by omega) ha hbm
              exact ⟨b', c', hb', hc', ((hs1.trans hs2).trans hs3).trans hr⟩
        · have hbe : b = m - 1 := by omega
          subst hbe
          have hs2 := Reaches.of_step_eq (step_mkState_unmarked_wrap (by omega) hc ha h2)
          obtain ⟨b', c', hb', hc', hr⟩ := reaches_a0_of_c0 (by omega) hc ha
          exact ⟨b', c', hb', hc', (hs1.trans hs2).trans hr⟩
    · by_cases ham : a + 1 < m
      · have hs1 := Reaches.of_step_eq (step_mkState_unmarked a hb hc h1)
        by_cases h2 : marked m c (a + 1)
        · have hs2 := Reaches.of_step_eq (step_mkState_marked b hc ham h2)
          by_cases h3 : marked m (a + 1) b
          · have hs3 := Reaches.of_step_eq (step_mkState_marked c ham hb h3)
            obtain ⟨b', c', hb', hc', hr⟩ := ih (a + 1) b c ham hb hc (by omega)
            exact ⟨b', c', hb', hc', ((hs1.trans hs2).trans hs3).trans hr⟩
          · by_cases hcm : c + 1 < m
            · have hs3 := Reaches.of_step_eq (step_mkState_unmarked c ham hb h3)
              obtain ⟨b', c', hb', hc', hr⟩ := ih (a + 1) b (c + 1) ham hb hcm (by omega)
              exact ⟨b', c', hb', hc', ((hs1.trans hs2).trans hs3).trans hr⟩
            · have hce : c = m - 1 := by omega
              subst hce
              have hs3 := Reaches.of_step_eq (step_mkState_unmarked_wrap (by omega) ham hb h3)
              obtain ⟨b', c', hb', hc', hr⟩ := reaches_a0_of_c0 (by omega) ham hb
              exact ⟨b', c', hb', hc', ((hs1.trans hs2).trans hs3).trans hr⟩
        · by_cases hbm : b + 1 < m
          · have hs2 := Reaches.of_step_eq (step_mkState_unmarked b hc ham h2)
            by_cases h3 : marked m (a + 1) (b + 1)
            · have hs3 := Reaches.of_step_eq (step_mkState_marked c ham hbm h3)
              obtain ⟨b', c', hb', hc', hr⟩ := ih (a + 1) (b + 1) c ham hbm hc (by omega)
              exact ⟨b', c', hb', hc', ((hs1.trans hs2).trans hs3).trans hr⟩
            · by_cases hcm : c + 1 < m
              · have hs3 := Reaches.of_step_eq (step_mkState_unmarked c ham hbm h3)
                obtain ⟨b', c', hb', hc', hr⟩ := ih (a + 1) (b + 1) (c + 1) ham hbm hcm (by omega)
                exact ⟨b', c', hb', hc', ((hs1.trans hs2).trans hs3).trans hr⟩
              · have hce : c = m - 1 := by omega
                subst hce
                have hs3 := Reaches.of_step_eq (step_mkState_unmarked_wrap (by omega) ham hbm h3)
                obtain ⟨b', c', hb', hc', hr⟩ := reaches_a0_of_c0 (by omega) ham hbm
                exact ⟨b', c', hb', hc', ((hs1.trans hs2).trans hs3).trans hr⟩
          · have hbe : b = m - 1 := by omega
            subst hbe
            have hs2 := Reaches.of_step_eq (step_mkState_unmarked_wrap (by omega) hc ham h2)
            obtain ⟨b', c', hb', hc', hr⟩ := reaches_a0_of_c0 (by omega) hc ham
            exact ⟨b', c', hb', hc', (hs1.trans hs2).trans hr⟩
      · have hae : a = m - 1 := by omega
        subst hae
        have hs1 := Reaches.of_step_eq (step_mkState_unmarked_wrap (by omega) hb hc h1)
        obtain ⟨b', c', hb', hc', hr⟩ := reaches_a0_of_c0 (by omega) hb hc
        exact ⟨b', c', hb', hc', hs1.trans hr⟩

theorem reaches_a0 {m : ℕ} (hm : 2 ≤ m) (x : State m) :
    ∃ b c : ℕ, b < m ∧ c < m ∧ Reaches m x (mkState m 0 b c) := by
  have : NeZero m := ⟨by omega⟩
  rw [← mkState_eq_of_val (by omega) x]
  exact reaches_a0_nat hm (3 * m - (x.1.val + x.2.1.val + x.2.2.val))
    x.1.val x.2.1.val x.2.2.val (ZMod.val_lt _) (ZMod.val_lt _) (ZMod.val_lt _) le_rfl

/-! ### Small cases m ∈ {1, 2, 3, 4, 5, 7} via single linear orbit scan -/

def markedB (m b c : ℕ) : Bool :=
  if m % 2 == 1 && b == 0 && c == m / 2 then false
  else if m % 2 == 1 && b == m - 1 && c == m / 2 then true
  else (b < m / 2 && m / 2 ≤ c && c < m) || (m / 2 < b && b < m && c == m - 1 - b)

theorem markedB_eq_decide (m b c : ℕ) : markedB m b c = decide (marked m b c) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff]
  unfold markedB marked
  by_cases h1 : m % 2 = 1 ∧ b = 0 ∧ c = m / 2
  · simp [h1]
  · have h1b : (m % 2 == 1 && b == 0 && c == m / 2) = false := by
      cases h_m : (m % 2 == 1) <;> cases h_b : (b == 0) <;> cases h_c : (c == m / 2) <;>
        simp_all
    rw [if_neg h1, h1b]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : m % 2 = 1 ∧ b = m - 1 ∧ c = m / 2
    · simp [h2]
    · have h2b : (m % 2 == 1 && b == m - 1 && c == m / 2) = false := by
        cases h_m : (m % 2 == 1) <;> cases h_b : (b == m - 1) <;> cases h_c : (c == m / 2) <;>
          simp_all
      rw [if_neg h2, h2b]
      simp [and_assoc]

def stepN (m : ℕ) (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let (a, b, c) := t
  if markedB m b c then (b, c, a) else (b, c, (a + 1) % m)

theorem stepN_sound (m : ℕ) (hm : 1 ≤ m) (a b c : ℕ) (ha : a < m) (hb : b < m) (hc : c < m) :
    let t' := stepN m (a, b, c)
    t'.1 < m ∧ t'.2.1 < m ∧ t'.2.2 < m ∧
      step m (mkState m a b c) = mkState m t'.1 t'.2.1 t'.2.2 := by
  have : NeZero m := ⟨by omega⟩
  simp only [stepN, markedB_eq_decide]
  by_cases hmk : marked m b c
  · simp only [hmk, decide_true, ↓reduceIte]
    exact ⟨hb, hc, ha, step_mkState_marked a hb hc hmk⟩
  · simp only [hmk, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨hb, hc, Nat.mod_lt _ (by omega), ?_⟩
    rw [step_mkState_unmarked a hb hc hmk]
    simp [mkState, ZMod.natCast_mod]

def orbitA0 (m : ℕ) : ℕ → ℕ × ℕ × ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | n + 1, t =>
    let rest := orbitA0 m n (stepN m t)
    if t.1 = 0 then (t.2.1, t.2.2) :: rest else rest

theorem mem_orbitA0_reaches (m : ℕ) (hm : 1 ≤ m) :
    ∀ (n : ℕ) (t : ℕ × ℕ × ℕ), t.1 < m → t.2.1 < m → t.2.2 < m →
      ∀ p ∈ orbitA0 m n t,
        Reaches m (mkState m t.1 t.2.1 t.2.2) (mkState m 0 p.1 p.2) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ hp; simp [orbitA0] at hp
  | succ n ih =>
    intro ⟨a, b, c⟩ ha hb hc p hp
    simp only [orbitA0] at hp
    have hs := stepN_sound m hm a b c ha hb hc
    obtain ⟨h1, h2, h3, h4⟩ := hs
    by_cases ha0 : a = 0
    · subst ha0
      simp only [↓reduceIte, List.mem_cons] at hp
      rcases hp with rfl | hmem
      · exact Reaches.refl _
      · have hr := ih (stepN m (0, b, c)) h1 h2 h3 p hmem
        exact (Reaches.of_step_eq h4).trans hr
    · simp only [ha0, ↓reduceIte] at hp
      have hr := ih (stepN m (a, b, c)) h1 h2 h3 p hp
      exact (Reaches.of_step_eq h4).trans hr

def checkSmall (m : ℕ) : Bool :=
  let L := orbitA0 m (m * m * m) (0, 0, 0)
  (List.range m).all fun b => (List.range m).all fun c => L.contains (b, c)

theorem main_of_checkSmall (m : ℕ) (hm : 2 ≤ m) (hchk : checkSmall m = true) :
    ∀ x : State m, Reaches m (0, 0, 0) x := by
  have hL : ∀ b c : ℕ, b < m → c < m → (b, c) ∈ orbitA0 m (m * m * m) (0, 0, 0) := by
    intro b c hb hc
    simp only [checkSmall, List.all_eq_true, List.mem_range, List.contains_eq_mem,
      decide_eq_true_eq] at hchk
    exact hchk b hb c hc
  intro x
  obtain ⟨b, c, hb, hc, h1⟩ := reaches_a0 hm x
  have h2 : Reaches m (mkState m 0 0 0) (mkState m 0 b c) :=
    mem_orbitA0_reaches m (by omega) (m * m * m) (0, 0, 0) (by dsimp; omega)
      (by dsimp; omega) (by dsimp; omega) (b, c) (hL b c hb hc)
  have h0 : mkState m 0 0 0 = (0, 0, 0) := by simp [mkState]
  rw [← h0]
  exact h2.trans (h1.symm (by omega))

theorem main_m1 : ∀ x : State 1, Reaches 1 (0, 0, 0) x := by
  intro ⟨a, b, c⟩
  exact ⟨0, by ext <;> exact Subsingleton.elim _ _⟩

theorem main_m2 : ∀ x : State 2, Reaches 2 (0, 0, 0) x :=
  main_of_checkSmall 2 (by omega) (by decide)

theorem main_m3 : ∀ x : State 3, Reaches 3 (0, 0, 0) x :=
  main_of_checkSmall 3 (by omega) (by decide)

theorem main_m4 : ∀ x : State 4, Reaches 4 (0, 0, 0) x :=
  main_of_checkSmall 4 (by omega) (by decide)

theorem main_m5 : ∀ x : State 5, Reaches 5 (0, 0, 0) x :=
  main_of_checkSmall 5 (by omega) (by decide)

theorem main_m7 : ∀ x : State 7, Reaches 7 (0, 0, 0) x :=
  main_of_checkSmall 7 (by omega) (by decide)

/-! ### Universal Straight-Line 3-Step Run Lemmas (valid for ALL m ≥ 6, even and odd) -/

theorem run_111 {m : ℕ} (k a b c : ℕ)
    (hstep : ∀ t < k,
      b + t < m ∧ c + t < m ∧ a + t + 1 < m ∧ b + t + 1 < m ∧
      ¬ marked m (b + t) (c + t) ∧
      ¬ marked m (c + t) (a + t + 1) ∧
      ¬ marked m (a + t + 1) (b + t + 1)) :
    Reaches m (mkState m a b c) (mkState m (a + k) (b + k) (c + k)) := by
  induction k generalizing a b c with
  | zero => simpa using Reaches.refl _
  | succ k ih =>
    have h0 := hstep 0 (by omega)
    simp only [Nat.add_zero] at h0
    obtain ⟨hb, hc, ha1, hb1, hm1, hm2, hm3⟩ := h0
    have s1 := step_mkState_unmarked a hb hc hm1
    have s2 := step_mkState_unmarked b hc ha1 hm2
    have s3 := step_mkState_unmarked c ha1 hb1 hm3
    have h3 : Reaches m (mkState m a b c) (mkState m (a + 1) (b + 1) (c + 1)) :=
      ⟨3, by simp [Function.iterate_succ_apply, s1, s2, s3]⟩
    have hrest := ih (a + 1) (b + 1) (c + 1) (fun t ht => by
      have h := hstep (t + 1) (by omega)
      rwa [show a + 1 + t = a + (t + 1) by omega,
        show b + 1 + t = b + (t + 1) by omega,
        show c + 1 + t = c + (t + 1) by omega])
    have hrw : mkState m (a + 1 + k) (b + 1 + k) (c + 1 + k) =
        mkState m (a + (k + 1)) (b + (k + 1)) (c + (k + 1)) := by
      congr 1 <;> omega
    rw [hrw] at hrest
    exact h3.trans hrest

theorem run_011 {m : ℕ} (k a b c : ℕ)
    (hstep : ∀ t < k,
      a < m ∧ b + t < m ∧ c + t < m ∧ b + t + 1 < m ∧
      marked m (b + t) (c + t) ∧
      ¬ marked m (c + t) a ∧
      ¬ marked m a (b + t + 1)) :
    Reaches m (mkState m a b c) (mkState m a (b + k) (c + k)) := by
  induction k generalizing b c with
  | zero => simpa using Reaches.refl _
  | succ k ih =>
    have h0 := hstep 0 (by omega)
    simp only [Nat.add_zero] at h0
    obtain ⟨ha, hb, hc, hb1, hm1, hm2, hm3⟩ := h0
    have s1 := step_mkState_marked a hb hc hm1
    have s2 := step_mkState_unmarked b hc ha hm2
    have s3 := step_mkState_unmarked c ha hb1 hm3
    have h3 : Reaches m (mkState m a b c) (mkState m a (b + 1) (c + 1)) :=
      ⟨3, by simp [Function.iterate_succ_apply, s1, s2, s3]⟩
    have hrest := ih (b + 1) (c + 1) (fun t ht => by
      have h := hstep (t + 1) (by omega)
      rwa [show b + 1 + t = b + (t + 1) by omega,
        show c + 1 + t = c + (t + 1) by omega])
    have hrw : mkState m a (b + 1 + k) (c + 1 + k) =
        mkState m a (b + (k + 1)) (c + (k + 1)) := by
      congr 1 <;> omega
    rw [hrw] at hrest
    exact h3.trans hrest

theorem run_101 {m : ℕ} (k a b c : ℕ)
    (hstep : ∀ t < k,
      b < m ∧ c + t < m ∧ a + t + 1 < m ∧
      ¬ marked m b (c + t) ∧
      marked m (c + t) (a + t + 1) ∧
      ¬ marked m (a + t + 1) b) :
    Reaches m (mkState m a b c) (mkState m (a + k) b (c + k)) := by
  induction k generalizing a c with
  | zero => simpa using Reaches.refl _
  | succ k ih =>
    have h0 := hstep 0 (by omega)
    simp only [Nat.add_zero] at h0
    obtain ⟨hb, hc, ha1, hm1, hm2, hm3⟩ := h0
    have s1 := step_mkState_unmarked a hb hc hm1
    have s2 := step_mkState_marked b hc ha1 hm2
    have s3 := step_mkState_unmarked c ha1 hb hm3
    have h3 : Reaches m (mkState m a b c) (mkState m (a + 1) b (c + 1)) :=
      ⟨3, by simp [Function.iterate_succ_apply, s1, s2, s3]⟩
    have hrest := ih (a + 1) (c + 1) (fun t ht => by
      have h := hstep (t + 1) (by omega)
      rwa [show a + 1 + t = a + (t + 1) by omega,
        show c + 1 + t = c + (t + 1) by omega])
    have hrw : mkState m (a + 1 + k) b (c + 1 + k) =
        mkState m (a + (k + 1)) b (c + (k + 1)) := by
      congr 1 <;> omega
    rw [hrw] at hrest
    exact h3.trans hrest

theorem run_110 {m : ℕ} (k a b c : ℕ)
    (hstep : ∀ t < k,
      b + t < m ∧ c < m ∧ a + t + 1 < m ∧ b + t + 1 < m ∧
      ¬ marked m (b + t) c ∧
      ¬ marked m c (a + t + 1) ∧
      marked m (a + t + 1) (b + t + 1)) :
    Reaches m (mkState m a b c) (mkState m (a + k) (b + k) c) := by
  induction k generalizing a b with
  | zero => simpa using Reaches.refl _
  | succ k ih =>
    have h0 := hstep 0 (by omega)
    simp only [Nat.add_zero] at h0
    obtain ⟨hb, hc, ha1, hb1, hm1, hm2, hm3⟩ := h0
    have s1 := step_mkState_unmarked a hb hc hm1
    have s2 := step_mkState_unmarked b hc ha1 hm2
    have s3 := step_mkState_marked c ha1 hb1 hm3
    have h3 : Reaches m (mkState m a b c) (mkState m (a + 1) (b + 1) c) :=
      ⟨3, by simp [Function.iterate_succ_apply, s1, s2, s3]⟩
    have hrest := ih (a + 1) (b + 1) (fun t ht => by
      have h := hstep (t + 1) (by omega)
      rwa [show a + 1 + t = a + (t + 1) by omega,
        show b + 1 + t = b + (t + 1) by omega])
    have hrw : mkState m (a + 1 + k) (b + 1 + k) c =
        mkState m (a + (k + 1)) (b + (k + 1)) c := by
      congr 1 <;> omega
    rw [hrw] at hrest
    exact h3.trans hrest

/-! ### Specialized Interior Octant Runs (both even and odd m ≥ 6) -/

theorem phase_LLL {m a b c k : ℕ} (hm : 6 ≤ m)
    (ha : a + k < m / 2) (hb : b + k < m / 2) (hc : c + k ≤ m / 2) :
    Reaches m (mkState m a b c) (mkState m (a + k) (b + k) (c + k)) := by
  apply run_111
  intro t ht
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩ <;>
    (unfold marked; split_ifs <;> omega)

theorem phase_LLH {m a b c k : ℕ} (hm : 6 ≤ m)
    (ha0 : 1 ≤ a) (ha : a < m / 2)
    (hb0 : 1 ≤ b) (hb : b + k < m / 2)
    (hc0 : m / 2 ≤ c) (hc : c + k < m)
    (hnd : ∀ t < k, ¬ (m / 2 < c + t ∧ c + t + a = m - 1)) :
    Reaches m (mkState m a b c) (mkState m a (b + k) (c + k)) := by
  apply run_011
  intro t ht
  have hndt := hnd t ht
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩ <;>
    (unfold marked; split_ifs <;> omega)

theorem phase_LHL_nodig {m a b c k : ℕ} (hm : 6 ≤ m)
    (ha : a + k < m / 2) (hb0 : m / 2 ≤ b) (hb : b + k < m)
    (hc0 : 1 ≤ c) (hc : c < m / 2)
    (hnd : ∀ t < k, ¬ (m / 2 < b + t ∧ b + t + c = m - 1)) :
    Reaches m (mkState m a b c) (mkState m (a + k) (b + k) c) := by
  apply run_110
  intro t ht
  have hndt := hnd t ht
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩ <;>
    (unfold marked; split_ifs <;> omega)

theorem phase_LHH_nodig {m a b c k : ℕ} (hm : 6 ≤ m)
    (ha : a + k < m / 2) (hb0 : m / 2 ≤ b) (hb : b + k < m)
    (hc0 : m / 2 ≤ c) (hc : c < m)
    (hnd : ∀ t < k, ¬ (m / 2 < c ∧ c + (a + t + 1) = m - 1)) :
    Reaches m (mkState m a b c) (mkState m (a + k) (b + k) c) := by
  apply run_110
  intro t ht
  have hndt := hnd t ht
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩ <;>
    (unfold marked; split_ifs <;> omega)

theorem phase_HHL_nodig {m a b c k : ℕ} (hm : 6 ≤ m)
    (ha0 : m / 2 ≤ a) (ha : a + k < m) (hb0 : m / 2 ≤ b) (hb : b < m)
    (hc0 : 1 ≤ c) (hc : c + k ≤ m / 2)
    (hnd : ∀ t < k, ¬ (m / 2 < b ∧ b + (c + t) = m - 1))
    (hodd : ∀ t < k, ¬ (m % 2 = 1 ∧ a + t + 1 = m - 1 ∧ b = m / 2)) :
    Reaches m (mkState m a b c) (mkState m (a + k) b (c + k)) := by
  apply run_101
  intro t ht
  have hndt := hnd t ht
  have hoddt := hodd t ht
  refine ⟨by omega, by omega, by omega, ?_, ?_, ?_⟩
  · unfold marked; split_ifs <;> omega
  · unfold marked
    rw [if_neg (by omega), if_neg (by omega)]
    exact Or.inl ⟨by omega, by omega, by omega⟩
  · intro h
    unfold marked at h
    rw [if_neg (by omega), if_neg hoddt] at h
    omega

theorem phase_HHH {m a b c k : ℕ} (hm : 6 ≤ m)
    (ha0 : m / 2 ≤ a + 1) (ha : a + k < m)
    (hb0 : m / 2 ≤ b) (hb : b + k < m)
    (hc0 : m / 2 ≤ c) (hc : c + k < m) :
    Reaches m (mkState m a b c) (mkState m (a + k) (b + k) (c + k)) := by
  apply run_111
  intro t ht
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩ <;>
    (unfold marked; split_ifs <;> omega)

/-- Single 3-step helper: `step^[3]` with explicit non-wrapping increments `da, db, dc ∈ {0, 1}`. -/
theorem step3_reaches {m : ℕ} (a b c a' b' c' : ℕ)
    (hb : b < m) (hc : c < m) (ha' : a' < m) (hb' : b' < m)
    (h1 : (marked m b c ∧ a' = a) ∨ (¬ marked m b c ∧ a' = a + 1))
    (h2 : (marked m c a' ∧ b' = b) ∨ (¬ marked m c a' ∧ b' = b + 1))
    (h3 : (marked m a' b' ∧ c' = c) ∨ (¬ marked m a' b' ∧ c' = c + 1)) :
    Reaches m (mkState m a b c) (mkState m a' b' c') := by
  have s1 : step m (mkState m a b c) = mkState m b c a' := by
    rcases h1 with ⟨hm1, haeq⟩ | ⟨hm1, haeq⟩
    · rw [haeq]; exact step_mkState_marked a hb hc hm1
    · rw [haeq]; exact step_mkState_unmarked a hb hc hm1
  have s2 : step m (mkState m b c a') = mkState m c a' b' := by
    rcases h2 with ⟨hm2, hbeq⟩ | ⟨hm2, hbeq⟩
    · rw [hbeq]; exact step_mkState_marked b hc ha' hm2
    · rw [hbeq]; exact step_mkState_unmarked b hc ha' hm2
  have s3 : step m (mkState m c a' b') = mkState m a' b' c' := by
    rcases h3 with ⟨hm3, hceq⟩ | ⟨hm3, hceq⟩
    · rw [hceq]; exact step_mkState_marked c ha' hb' hm3
    · rw [hceq]; exact step_mkState_unmarked c ha' hb' hm3
  exact ⟨3, by simp [Function.iterate_succ_apply, s1, s2, s3]⟩

/-! ### Reusable Exit Helpers (both even and odd m ≥ 6) -/

theorem exit_from_b_top {m : ℕ} (a c : ℕ) (hm : 6 ≤ m)
    (ha : a + 1 < m) (hc : c + 1 < m)
    (hm1 : ¬ marked m (m - 1) c)
    (hm2 : ¬ marked m c (a + 1))
    (hm3 : ¬ marked m (a + 1) 0) :
    Reaches m (mkState m a (m - 1) c)
      (mkState m 0 (c + 1) (if marked m 0 (c + 1) then a + 1 else a + 2)) := by
  have s1 := step_mkState_unmarked a (by omega) (by omega) hm1
  have s2 := step_mkState_unmarked_wrap (by omega) (by omega) ha hm2
  have s3 := step_mkState_unmarked c ha (by omega) hm3
  have h3 : Reaches m (mkState m a (m - 1) c) (mkState m (a + 1) 0 (c + 1)) :=
    ⟨3, by simp [Function.iterate_succ_apply, s1, s2, s3]⟩
  by_cases h4 : marked m 0 (c + 1)
  · simp only [h4, ↓reduceIte]
    exact h3.trans (Reaches.of_step_eq (step_mkState_marked (a + 1) (by omega) hc h4))
  · simp only [h4, ↓reduceIte]
    exact h3.trans (Reaches.of_step_eq (step_mkState_unmarked (a + 1) (by omega) hc h4))

theorem exit_from_b_top_c_top {m : ℕ} (a : ℕ) (hm : 6 ≤ m) (ha : a + 2 < m)
    (hm2 : ¬ marked m (m - 1) (a + 1)) :
    Reaches m (mkState m a (m - 1) (m - 1)) (mkState m 0 0 (a + 2)) := by
  have hm1 : ¬ marked m (m - 1) (m - 1) := by unfold marked; split_ifs <;> omega
  have hm3 : ¬ marked m (a + 1) 0 := by unfold marked; split_ifs <;> omega
  have hm4 : ¬ marked m 0 0 := by unfold marked; split_ifs <;> omega
  have s1 := step_mkState_unmarked a (by omega) (by omega) hm1
  have s2 := step_mkState_unmarked_wrap (by omega) (by omega) (by omega) hm2
  have s3 := step_mkState_unmarked_wrap (by omega) (by omega) (by omega) hm3
  have s4 := step_mkState_unmarked (a + 1) (by omega) (by omega) hm4
  exact ⟨4, by simp [Function.iterate_succ_apply, s1, s2, s3, s4]⟩

theorem reaches_to {m a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (hr : Reaches m (mkState m a₁ b₁ c₁) (mkState m a₂ b₂ c₂))
    (a₃ b₃ c₃ : ℕ) (ha : a₂ = a₃) (hb : b₂ = b₃) (hc : c₂ = c₃) :
    Reaches m (mkState m a₁ b₁ c₁) (mkState m a₃ b₃ c₃) := by
  subst ha; subst hb; subst hc; exact hr

/-! ### Section 2: Exact 2D Return Map `R_even` for `m = 2 * h` (`h ≥ 3`) -/

def R_even (h : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  let m := 2 * h
  let b := p.1
  let c := p.2
  if b = 0 then
    if c = 0 then (0, 1)
    else if c < h then (c, 1)
    else (c, 0)
  else if c = 0 then
    if b = m - 1 then (0, 0)
    else (1, b + 1)
  else if c = m - 1 then
    if b < h then (b, 0)
    else (0, m + 1 - b)
  else if b < h ∧ h ≤ c then
    if b = h - 1 then (h, c)
    else (b + 1, c + 1)
  else if b < h ∧ c < h then
    if b = 1 then
      if c ≤ 2 then (m - 1, m - c)
      else (0, m + 2 - c)
    else if c = 1 then (m - 1 - b, m - 1)
    else if c < b then (m - b, m - c)
    else if c = b then
      if b = 2 then (m - 2, m - 1)
      else (m + 1 - b, m + 1 - b)
    else if c = b + 1 then (m - b, m - 1 - b)
    else (m + 1 - b, m + 1 - c)
  else if h ≤ b ∧ c < h then
    if b = h ∧ c = h - 1 then (h + 1, h + 1)
    else if b + c = m - 1 then (b + 1, c)
    else if b + c < m - 1 then (c + 1, m - b)
    else if c = h - 1 then (h, m - b)
    else (c + 1, m + 1 - b)
  else
    if b = h then
      if c = h then (h + 1, h)
      else if c = m - 2 then (0, h + 2)
      else (c + 2, h + 1)
    else if b = h + 1 ∧ c = h then (h + 1, h - 1)
    else if c + 1 < b then (c + 1, m - b)
    else (c + 1, m + 1 - b)

theorem R_even_lt {h : ℕ} (hh : 3 ≤ h) {p : ℕ × ℕ} (hb : p.1 < 2 * h) (hc : p.2 < 2 * h) :
    (R_even h p).1 < 2 * h ∧ (R_even h p).2 < 2 * h := by
  rcases p with ⟨b, c⟩
  dsimp at hb hc
  unfold R_even
  dsimp
  by_cases h1 : b = 0
  · simp only [h1, ↓reduceIte]; split_ifs <;> exact ⟨by omega, by omega⟩
  simp only [h1, ↓reduceIte]
  by_cases h2 : c = 0
  · simp only [h2, ↓reduceIte]; split_ifs <;> exact ⟨by omega, by omega⟩
  simp only [h2, ↓reduceIte]
  by_cases h3 : c = 2 * h - 1
  · simp only [h3, ↓reduceIte]; split_ifs <;> exact ⟨by omega, by omega⟩
  simp only [h3, ↓reduceIte]
  by_cases h4 : b < h ∧ h ≤ c
  · simp only [h4, and_self, ↓reduceIte]; split_ifs <;> exact ⟨by omega, by omega⟩
  simp only [h4, ↓reduceIte]
  by_cases h5 : b < h ∧ c < h
  · simp only [h5, and_self, ↓reduceIte]; split_ifs <;> exact ⟨by omega, by omega⟩
  simp only [h5, ↓reduceIte]
  by_cases h6 : h ≤ b ∧ c < h
  · simp only [h6, and_self, ↓reduceIte]; split_ifs <;> exact ⟨by omega, by omega⟩
  simp only [h6, ↓reduceIte]
  split_ifs <;> exact ⟨by omega, by omega⟩

theorem marked_even_iff {h b c : ℕ} :
    marked (2 * h) b c ↔
      (b < h ∧ h ≤ c ∧ c < 2 * h) ∨ (h < b ∧ b < 2 * h ∧ c = 2 * h - 1 - b) := by
  unfold marked
  have hmod : (2 * h) % 2 = 0 := by omega
  have hdiv : (2 * h) / 2 = h := by omega
  simp [hmod, hdiv]

theorem reaches_R_even {h : ℕ} (hh : 3 ≤ h) (b c : ℕ) (hb : b < 2 * h) (hc : c < 2 * h) :
    Reaches (2 * h) (mkState (2 * h) 0 b c)
      (mkState (2 * h) 0 (R_even h (b, c)).1 (R_even h (b, c)).2) := by
  have hm : 6 ≤ 2 * h := by omega
  unfold R_even
  dsimp
  by_cases hb0 : b = 0
  · subst hb0
    simp only [↓reduceIte]
    by_cases hc0 : c = 0
    · subst hc0; simp only [↓reduceIte]
      have hmk : ¬ marked (2 * h) 0 0 := by rw [marked_even_iff]; omega
      exact Reaches.of_step_eq (step_mkState_unmarked 0 (by omega) (by omega) hmk)
    · simp only [hc0, ↓reduceIte]
      by_cases hch : c < h
      · simp only [hch, ↓reduceIte]
        have hmk : ¬ marked (2 * h) 0 c := by rw [marked_even_iff]; omega
        exact Reaches.of_step_eq (step_mkState_unmarked 0 (by omega) hc hmk)
      · simp only [hch, ↓reduceIte]
        have hmk : marked (2 * h) 0 c := by rw [marked_even_iff]; exact Or.inl ⟨by omega, by omega, hc⟩
        exact Reaches.of_step_eq (step_mkState_marked 0 (by omega) hc hmk)
  simp only [hb0, ↓reduceIte]
  by_cases hc0 : c = 0
  · subst hc0
    simp only [↓reduceIte]
    by_cases hbm : b = 2 * h - 1
    · subst hbm; simp only [↓reduceIte]
      have h1 : marked (2 * h) (2 * h - 1) 0 := by
        rw [marked_even_iff]; exact Or.inr ⟨by omega, by omega, by omega⟩
      have h2 : ¬ marked (2 * h) 0 0 := by rw [marked_even_iff]; omega
      have s1 := step_mkState_marked 0 (by omega) (by omega) h1
      have s2 := step_mkState_unmarked_wrap (by omega) (by omega) (by omega) h2
      exact ⟨2, by simp [Function.iterate_succ_apply, s1, s2]⟩
    · simp only [hbm, ↓reduceIte]
      have h1 : ¬ marked (2 * h) b 0 := by rw [marked_even_iff]; omega
      have h2 : ¬ marked (2 * h) 0 1 := by rw [marked_even_iff]; omega
      have s1 := step_mkState_unmarked 0 hb (by omega) h1
      have s2 := step_mkState_unmarked b (by omega) (by omega) h2
      exact ⟨2, by simp [Function.iterate_succ_apply, s1, s2]⟩
  simp only [hc0, ↓reduceIte]
  by_cases hcm : c = 2 * h - 1
  · subst hcm
    simp only [↓reduceIte]
    by_cases hbh : b < h
    · simp only [hbh, ↓reduceIte]
      have h1 : marked (2 * h) b (2 * h - 1) := by
        rw [marked_even_iff]; exact Or.inl ⟨hbh, by omega, by omega⟩
      have h2 : marked (2 * h) (2 * h - 1) 0 := by
        rw [marked_even_iff]; exact Or.inr ⟨by omega, by omega, by omega⟩
      have h3 : ¬ marked (2 * h) 0 b := by rw [marked_even_iff]; omega
      have s1 := step_mkState_marked 0 hb (by omega) h1
      have s2 := step_mkState_marked b (by omega) (by omega) h2
      have s3 := step_mkState_unmarked_wrap (by omega) (by omega) hb h3
      exact ⟨3, by simp [Function.iterate_succ_apply, s1, s2, s3]⟩
    · simp only [hbh, ↓reduceIte]
      have r1 := reaches_to (phase_LHH_nodig (m := 2 * h) (a := 0) (b := b) (c := 2 * h - 1)
        (k := 2 * h - 1 - b) hm (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun t ht => by omega)) (2 * h - 1 - b) (2 * h - 1) (2 * h - 1) (by omega) (by omega) rfl
      have r2 := exit_from_b_top_c_top (m := 2 * h) (2 * h - 1 - b) hm (by omega)
        (by rw [marked_even_iff]; omega)
      exact reaches_to (r1.trans r2) 0 0 (2 * h + 1 - b) rfl rfl (by omega)
  simp only [hcm, ↓reduceIte]
  by_cases hTR : b < h ∧ h ≤ c
  · simp only [hTR, and_self, ↓reduceIte]
    by_cases hbh1 : b = h - 1
    · subst hbh1; simp only [↓reduceIte]
      exact step3_reaches 0 (h - 1) c 0 h c (by omega) hc (by omega) (by omega)
        (Or.inl ⟨by rw [marked_even_iff]; exact Or.inl ⟨by omega, by omega, hc⟩, rfl⟩)
        (Or.inr ⟨by rw [marked_even_iff]; omega, by omega⟩)
        (Or.inl ⟨by rw [marked_even_iff]; exact Or.inl ⟨by omega, by omega, by omega⟩, rfl⟩)
    · simp only [hbh1, ↓reduceIte]
      exact step3_reaches 0 b c 0 (b + 1) (c + 1) hb hc (by omega) (by omega)
        (Or.inl ⟨by rw [marked_even_iff]; exact Or.inl ⟨by omega, by omega, hc⟩, rfl⟩)
        (Or.inr ⟨by rw [marked_even_iff]; omega, rfl⟩)
        (Or.inr ⟨by rw [marked_even_iff]; omega, rfl⟩)
  simp only [hTR, ↓reduceIte]
  by_cases hTL : b < h ∧ c < h
  · simp only [hTL, and_self, ↓reduceIte]
    rcases hTL with ⟨hbh, hch⟩
    by_cases hb1 : b = 1
    · subst hb1; simp only [↓reduceIte]
      by_cases hc2 : c ≤ 2
      · simp only [hc2, ↓reduceIte]
        by_cases hc1 : c = 1
        · subst hc1
          have r1 := reaches_to (phase_LLL (m := 2 * h) (a := 0) (b := 1) (c := 1) (k := h - 2)
            hm (by omega) (by omega) (by omega)) (h - 2) (h - 1) (h - 1) (by omega) (by omega) (by omega)
          have r2 := step3_reaches (m := 2 * h) (h - 2) (h - 1) (h - 1) (h - 1) h (h - 1)
            (by omega) (by omega) (by omega) (by omega)
            (Or.inr ⟨by rw [marked_even_iff]; omega, by omega⟩)
            (Or.inr ⟨by rw [marked_even_iff]; omega, by omega⟩)
            (Or.inl ⟨by rw [marked_even_iff]; exact Or.inl ⟨by omega, by omega, by omega⟩, rfl⟩)
          have r3 := step3_reaches (m := 2 * h) (h - 1) h (h - 1) h h h
            (by omega) (by omega) (by omega) (by omega)
            (Or.inr ⟨by rw [marked_even_iff]; omega, by omega⟩)
            (Or.inl ⟨by rw [marked_even_iff]; exact Or.inl ⟨by omega, by omega, by omega⟩, rfl⟩)
            (Or.inr ⟨by rw [marked_even_iff]; omega, by omega⟩)
          have r4 := reaches_to (phase_HHH (m := 2 * h) (a := h) (b := h) (c := h) (k := h - 1)
            hm (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
            (2 * h - 1) (2 * h - 1) (2 * h - 1) (by omega) (by omega) (by omega)
          have s1 := step_mkState_unmarked_wrap (m := 2 * h) (b := 2 * h - 1) (c := 2 * h - 1)
            (by omega) (by omega) (by omega) (by rw [marked_even_iff]; omega)
          have s2 := step_mkState_marked (m := 2 * h) (2 * h - 1) (b := 2 * h - 1) (c := 0)
            (by omega) (by omega) (by rw [marked_even_iff]; exact Or.inr ⟨by omega, by omega, by omega⟩)
          have s3 := step_mkState_marked (m := 2 * h) (2 * h - 1) (b := 0) (c := 2 * h - 1)
            (by omega) (by omega) (by rw [marked_even_iff]; exact Or.inl ⟨by omega, by omega, by omega⟩)
          have r5 : Reaches (2 * h) (mkState (2 * h) (2 * h - 1) (2 * h - 1) (2 * h - 1))
              (mkState (2 * h) 0 (2 * h - 1) (2 * h - 1)) :=
            ⟨3, by simp [Function.iterate_succ_apply, s1, s2, s3]⟩
          exact reaches_to (((r1.trans r2).trans r3).trans (r4.trans r5))
            0 (2 * h - 1) (2 * h - 1) rfl rfl rfl
        · have hce2 : c = 2 := by omega
          subst hce2
          have r1 := reaches_to (phase_LLL (m := 2 * h) (a := 0) (b := 1) (c := 2) (k := h - 2)
            hm (by omega) (by omega) (by omega)) (h - 2) (h - 1) h (by omega) (by omega) (by omega)
          have r2 := step3_reaches (m := 2 * h) (h - 2) (h - 1) h (h - 2) h h
            (by omega) (by omega) (by omega) (by omega)
            (Or.inl ⟨by rw [marked_even_iff]; exact Or.inl ⟨by omega, by omega, by omega⟩, rfl⟩)
            (Or.inr ⟨by rw [marked_even_iff]; omega, by omega⟩)
            (Or.inl ⟨by rw [marked_even_iff]; exact Or.inl ⟨by omega, by omega, by omega⟩, rfl⟩)
          have r3 := step3_reaches (m := 2 * h) (h - 2) h h (h - 1) (h + 1) h
            (by omega) (by omega) (by omega) (by omega)
            (Or.inr ⟨by rw [marked_even_iff]; omega, by omega⟩)
            (Or.inr ⟨by rw [marked_even_iff]; omega, rfl⟩)
            (Or.inl ⟨by rw [marked_even_iff]; exact Or.inl ⟨by omega, by omega, by omega⟩, rfl⟩)
          have r4 := reaches_to (phase_HHH (m := 2 * h) (a := h - 1) (b := h + 1) (c := h)
            (k := h - 2) hm (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
            (2 * h - 3) (2 * h - 1) (2 * h - 2) (by omega) (by omega) (by omega)
          have r5 := exit_from_b_top (m := 2 * h) (2 * h - 3) (2 * h - 2) hm (by omega) (by omega)
            (by rw [marked_even_iff]; omega) (by rw [marked_even_iff]; omega)
            (by rw [marked_even_iff]; omega)
          have hm0 : marked (2 * h) 0 (2 * h - 2 + 1) := by
            rw [marked_even_iff]; exact Or.inl ⟨by omega, by omega, by omega⟩
          simp only [hm0, ↓reduceIte] at r5
          exact reaches_to (((r1.trans r2).trans r3).trans (r4.trans r5))
            0 (2 * h - 1) (2 * h - 2) rfl (by omega) (by omega)
      · simp only [hc2, ↓reduceIte]
        have r1 := reaches_to (phase_LLL (m := 2 * h) (a := 0) (b := 1) (c := c) (k := h - c)
          hm (by omega) (by omega) (by omega)) (h - c) (h + 1 - c) h (by omega) (by omega) (by omega)
        have r2 := reaches_to (phase_LLH (m := 2 * h) (a := h - c) (b := h + 1 - c) (c := h)
          (k := c - 2) hm (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (fun t ht => by omega)) (h - c) (h - 1) (h + c - 2) rfl (by omega) (by omega)
        have r3 := step3_reaches (m := 2 * h) (h - c) (h - 1) (h + c - 2) (h - c) h (h + c - 2)
          (by omega) (by omega) (by omega) (by omega)
          (Or.inl ⟨by rw [marked_even_iff]; exact Or.inl ⟨by omega, by omega, by omega⟩, rfl⟩)
          (Or.inr ⟨by rw [marked_even_iff]; omega, by omega⟩)
          (Or.inl ⟨by rw [marked_even_iff]; exact Or.inl ⟨by omega, by omega, by omega⟩, rfl⟩)
        have r4 := step3_reaches (m := 2 * h) (h - c) h (h + c - 2) (h - c + 1) h (h + c - 2)
          (by omega) (by omega) (by omega) (by omega)
          (Or.inr ⟨by rw [marked_even_iff]; omega, rfl⟩)
          (Or.inl ⟨by rw [marked_even_iff]; exact Or.inr ⟨by omega, by omega, by omega⟩, rfl⟩)
          (Or.inl ⟨by rw [marked_even_iff]; exact Or.inl ⟨by omega, by omega, by omega⟩, rfl⟩)
        have r5 := reaches_to (phase_LHH_nodig (m := 2 * h) (a := h - c + 1) (b := h)
          (c := h + c - 2) (k := c - 2) hm (by omega) (by omega) (by omega) (by omega) (by omega)
          (fun t ht => by omega)) (h - 1) (h + c - 2) (h + c - 2) (by omega) (by omega) rfl
        have r6 := reaches_to (phase_HHH (m := 2 * h) (a := h - 1) (b := h + c - 2)
          (c := h + c - 2) (k := h - c + 1) hm (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)) (2 * h - c) (2 * h - 1) (2 * h - 1) (by omega) (by omega) (by omega)
        have r7 := exit_from_b_top_c_top (m := 2 * h) (2 * h - c) hm (by omega)
          (by rw [marked_even_iff]; omega)
        exact reaches_to ((((r1.trans r2).trans r3).trans (r4.trans r5)).trans (r6.trans r7))
          0 0 (2 * h + 2 - c) rfl rfl (by omega)
    · simp only [hb1, ↓reduceIte]
      by_cases hc1 : c = 1
      · subst hc1; simp only [↓reduceIte]
        have r1 := reaches_to (phase_LLL (m := 2 * h) (a := 0) (b := b) (c := 1) (k := h - 1 - b)
          hm (by omega) (by omega) (by omega)) (h - 1 - b) (h - 1) (h - b) (by omega) (by omega) (by omega)
        have r2 := step3_reaches (m := 2 * h) (h - 1 - b) (h - 1) (h - b) (h - b) h (h - b)
          (by omega) (by omega) (by omega) (by omega)
          (Or.inr ⟨by rw [marked_even_iff]; omega, by omega⟩)
          (Or.inr ⟨by rw [marked_even_iff]; omega, by omega⟩)
          (Or.inl ⟨by rw [marked_even_iff]; exact Or.inl ⟨by omega, by omega, by omega⟩, rfl⟩)
        have r3 := reaches_to (phase_LHL_nodig (m := 2 * h) (a := h - b) (b := h) (c := h - b)
          (k := b - 1) hm (by omega) (by omega) (by omega) (by omega) (by omega)
          (fun t ht => by omega)) (h - 1) (h + b - 1) (h - b) (by omega) (by omega) rfl
        have r4 := step3_reaches (m := 2 * h) (h - 1) (h + b - 1) (h - b) (h - 1) (h + b) (h - b)
          (by omega) (by omega) (by omega) (by omega)
          (Or.inl ⟨by rw [marked_even_iff]; exact Or.inr ⟨by omega, by omega, by omega⟩, rfl⟩)
          (Or.inr ⟨by rw [marked_even_iff]; omega, by omega⟩)
          (Or.inl ⟨by rw [marked_even_iff]; exact Or.inl ⟨by omega, by omega, by omega⟩, rfl⟩)
        have r5 := step3_reaches (m := 2 * h) (h - 1) (h + b) (h - b) h (h + b) (h - b + 1)
          (by omega) (by omega) (by omega) (by omega)
          (Or.inr ⟨by rw [marked_even_iff]; omega, by omega⟩)
          (Or.inl ⟨by rw [marked_even_iff]; exact Or.inl ⟨by omega, by omega, by omega⟩, rfl⟩)
          (Or.inr ⟨by rw [marked_even_iff]; omega, rfl⟩)
        have r6 := reaches_to (phase_HHL_nodig (m := 2 * h) (a := h) (b := h + b) (c := h - b + 1)
          (k := b - 1) hm (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (fun t ht => by omega) (fun t ht => by omega)) (h + b - 1) (h + b) h (by omega) rfl (by omega)
        have r7 := reaches_to (phase_HHH (m := 2 * h) (a := h + b - 1) (b := h + b) (c := h)
          (k := h - 1 - b) hm (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          (2 * h - 2) (2 * h - 1) (2 * h - 1 - b) (by omega) (by omega) (by omega)
        have s1 := step_mkState_unmarked (m := 2 * h) (2 * h - 2) (b := 2 * h - 1) (c := 2 * h - 1 - b)
          (by omega) (by omega) (by rw [marked_even_iff]; omega)
        rw [show 2 * h - 2 + 1 = 2 * h - 1 by omega] at s1
        have s2 := step_mkState_unmarked_wrap (m := 2 * h) (b := 2 * h - 1 - b) (c := 2 * h - 1)
          (by omega) (by omega) (by omega) (by rw [marked_even_iff]; omega)
        have s3 := step_mkState_marked (m := 2 * h) (2 * h - 1 - b) (b := 2 * h - 1) (c := 0)
          (by omega) (by omega) (by rw [marked_even_iff]; exact Or.inr ⟨by omega, by omega, by omega⟩)
        have s4 := step_mkState_marked (m := 2 * h) (2 * h - 1) (b := 0) (c := 2 * h - 1 - b)
          (by omega) (by omega) (by rw [marked_even_iff]; exact Or.inl ⟨by omega, by omega, by omega⟩)
        have r8 : Reaches (2 * h) (mkState (2 * h) (2 * h - 2) (2 * h - 1) (2 * h - 1 - b))
            (mkState (2 * h) 0 (2 * h - 1 - b) (2 * h - 1)) :=
          ⟨4, by simp [Function.iterate_succ_apply, s1, s2, s3, s4]⟩
        exact ((((r1.trans r2).trans (r3.trans r4)).trans (r5.trans r6)).trans (r7.trans r8))
      simp only [hc1, ↓reduceIte]
      by_cases hcb : c < b
      · simp only [hcb, ↓reduceIte]
        have r1 := reaches_to (phase_LLL (m := 2 * h) (a := 0) (b := b) (c := c) (k := h - 1 - b)
          hm (by omega) (by omega) (by omega))
          (h - 1 - b) (h - 1) (h - 1 - b + c) (by omega) (by omega) (by omega)
        have r2 := step3_reaches (m := 2 * h) (h - 1 - b) (h - 1) (h - 1 - b + c)
          (h - b) h (h - 1 - b + c) (by omega) (by omega) (by omega) (by omega)
          (Or.inr ⟨by rw [marked_even_iff]; omega, by omega⟩)
          (Or.inr ⟨by rw [marked_even_iff]; omega, by omega⟩)
          (Or.inl ⟨by rw [marked_even_iff]; exact Or.inl ⟨by omega, by omega, by omega⟩, rfl⟩)
        have r3 := reaches_to (phase_LHL_nodig (m := 2 * h) (a := h - b) (b := h)
          (c := h - 1 - b + c) (k := b - c) hm (by omega) (by omega) (by omega) (by omega) (by omega)
          (fun t ht => by omega)) (h - c) (h + b - c) (h - 1 - b + c) (by omega) (by omega) rfl
        have r4 := step3_reaches (m := 2 * h) (h - c) (h + b - c) (h - 1 - b + c)
          (h - c) (h + b - c + 1) (h - 1 - b + c) (by omega) (by omega) (by omega) (by omega)
          (Or.inl ⟨by rw [marked_even_iff]; exact Or.inr ⟨by omega, by omega, by omega⟩, rfl⟩)
          (Or.inr ⟨by rw [marked_even_iff]; omega, rfl⟩)
          (Or.inl ⟨by rw [marked_even_iff]; exact Or.inl ⟨by omega, by omega, by omega⟩, rfl⟩)
        have r5 := reaches_to (phase_LHL_nodig (m := 2 * h) (a := h - c) (b := h + b - c + 1)
          (c := h - 1 - b + c) (k := c - 1) hm (by omega) (by omega) (by omega) (by omega) (by omega)
          (fun t ht => by omega)) (h - 1) (h + b) (h - 1 - b + c) (by omega) (by omega) rfl
        have r6 := step3_reaches (m := 2 * h) (h - 1) (h + b) (h - 1 - b + c)
          h (h + b) (h - b + c) (by omega) (by omega) (by omega) (by omega)
          (Or.inr ⟨by rw [marked_even_iff]; omega, by omega⟩)
          (Or.inl ⟨by rw [marked_even_iff]; exact Or.inl ⟨by omega, by omega, by omega⟩, rfl⟩)
          (Or.inr ⟨by rw [marked_even_iff]; omega, by omega⟩)
        have r7 := reaches_to (phase_HHL_nodig (m := 2 * h) (a := h) (b := h + b) (c := h - b + c)
          (k := b - c) hm (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (fun t ht => by omega) (fun t ht => by omega))
          (h + b - c) (h + b) h (by omega) rfl (by omega)
        have r8 := reaches_to (phase_HHH (m := 2 * h) (a := h + b - c) (b := h + b) (c := h)
          (k := h - 1 - b) hm (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          (2 * h - 1 - c) (2 * h - 1) (2 * h - 1 - b) (by omega) (by omega) (by omega)
        have r9 := exit_from_b_top (m := 2 * h) (2 * h - 1 - c) (2 * h - 1 - b) hm
          (by omega) (by omega) (by rw [marked_even_iff]; omega)
          (by rw [marked_even_iff]; omega) (by rw [marked_even_iff]; omega)
        have hm0 : marked (2 * h) 0 (2 * h - 1 - b + 1) := by
          rw [marked_even_iff]; exact Or.inl ⟨by omega, by omega, by omega⟩
        simp only [hm0, ↓reduceIte] at r9
        exact reaches_to (((((r1.trans r2).trans (r3.trans r4)).trans (r5.trans r6)).trans
          (r7.trans r8)).trans r9) 0 (2 * h - b) (2 * h - c) rfl (by omega) (by omega)
      simp only [hcb, ↓reduceIte]
      by_cases hceb : c = b
      · subst c; simp only [↓reduceIte]
        have r1 := reaches_to (phase_LLL (m := 2 * h) (a := 0) (b := b) (c := b) (k := h - 1 - b)
          hm (by omega) (by omega) (by omega)) (h - 1 - b) (h - 1) (h - 1) (by omega) (by omega) (by omega)
        have r2 := step3_reaches (m := 2 * h) (h - 1 - b) (h - 1) (h - 1) (h - b) h (h - 1)
          (by omega) (by omega) (by omega) (by omega)
          (Or.inr ⟨by rw [marked_even_iff]; omega, by omega⟩)
          (Or.inr ⟨by rw [marked_even_iff]; omega, by omega⟩)
          (Or.inl ⟨by rw [marked_even_iff]; exact Or.inl ⟨by omega, by omega, by omega⟩, rfl⟩)
        have r3 := reaches_to (phase_LHL_nodig (m := 2 * h) (a := h - b) (b := h) (c := h - 1)
          (k := b - 1) hm (by omega) (by omega) (by omega) (by omega) (by omega)
          (fun t ht => by omega)) (h - 1) (h + b - 1) (h - 1) (by omega) (by omega) rfl
        have r4 := step3_reaches (m := 2 * h) (h - 1) (h + b - 1) (h - 1) h (h + b - 1) h
          (by omega) (by omega) (by omega) (by omega)
          (Or.inr ⟨by rw [marked_even_iff]; omega, by omega⟩)
          (Or.inl ⟨by rw [marked_even_iff]; exact Or.inl ⟨by omega, by omega, by omega⟩, rfl⟩)
          (Or.inr ⟨by rw [marked_even_iff]; omega, by omega⟩)
        by_cases hb2 : b = 2
        · subst hb2; simp only [↓reduceIte]
          have r5 := reaches_to (phase_HHH (m := 2 * h) (a := h) (b := h + 1) (c := h)
            (k := h - 2) hm (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
            (2 * h - 2) (2 * h - 1) (2 * h - 2) (by omega) (by omega) (by omega)
          have s1 := step_mkState_unmarked (m := 2 * h) (2 * h - 2) (b := 2 * h - 1) (c := 2 * h - 2)
            (by omega) (by omega) (by rw [marked_even_iff]; omega)
          rw [show 2 * h - 2 + 1 = 2 * h - 1 by omega] at s1
          have s2 := step_mkState_unmarked_wrap (m := 2 * h) (b := 2 * h - 2) (c := 2 * h - 1)
            (by omega) (by omega) (by omega) (by rw [marked_even_iff]; omega)
          have s3 := step_mkState_marked (m := 2 * h) (2 * h - 2) (b := 2 * h - 1) (c := 0)
            (by omega) (by omega) (by rw [marked_even_iff]; exact Or.inr ⟨by omega, by omega, by omega⟩)
          have s4 := step_mkState_marked (m := 2 * h) (2 * h - 1) (b := 0) (c := 2 * h - 2)
            (by omega) (by omega) (by rw [marked_even_iff]; exact Or.inl ⟨by omega, by omega, by omega⟩)
          have r6 : Reaches (2 * h) (mkState (2 * h) (2 * h - 2) (2 * h - 1) (2 * h - 2))
              (mkState (2 * h) 0 (2 * h - 2) (2 * h - 1)) :=
            ⟨4, by simp [Function.iterate_succ_apply, s1, s2, s3, s4]⟩
          exact (((r1.trans r2).trans (r3.trans r4)).trans (r5.trans r6))
        · simp only [hb2, ↓reduceIte]
          have r5 := reaches_to (phase_HHH (m := 2 * h) (a := h) (b := h + b - 1) (c := h)
            (k := h - b) hm (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
            (2 * h - b) (2 * h - 1) (2 * h - b) (by omega) (by omega) (by omega)
          have r6 := exit_from_b_top (m := 2 * h) (2 * h - b) (2 * h - b) hm
            (by omega) (by omega) (by rw [marked_even_iff]; omega)
            (by rw [marked_even_iff]; omega) (by rw [marked_even_iff]; omega)
          have hm0 : marked (2 * h) 0 (2 * h - b + 1) := by
            rw [marked_even_iff]; exact Or.inl ⟨by omega, by omega, by omega⟩
          simp only [hm0, ↓reduceIte] at r6
          exact reaches_to (((r1.trans r2).trans (r3.trans r4)).trans (r5.trans r6))
            0 (2 * h + 1 - b) (2 * h + 1 - b) rfl (by omega) (by omega)
      simp only [hceb, ↓reduceIte]
      by_cases hcb1 : c = b + 1
      · subst hcb1; simp only [↓reduceIte]
        have r1 := reaches_to (phase_LLL (m := 2 * h) (a := 0) (b := b) (c := b + 1)
          (k := h - 1 - b) hm (by omega) (by omega) (by omega))
          (h - 1 - b) (h - 1) h (by omega) (by omega) (by omega)
        have r2 := step3_reaches (m := 2 * h) (h - 1 - b) (h - 1) h (h - 1 - b) h h
          (by omega) (by omega) (by omega) (by omega)
          (Or.inl ⟨by rw [marked_even_iff]; exact Or.inl ⟨by omega, by omega, by omega⟩, rfl⟩)
          (Or.inr ⟨by rw [marked_even_iff]; omega, by omega⟩)
          (Or.inl ⟨by rw [marked_even_iff]; exact Or.inl ⟨by omega, by omega, by omega⟩, rfl⟩)
        have r3 := reaches_to (phase_LHH_nodig (m := 2 * h) (a := h - 1 - b) (b := h) (c := h)
          (k := b) hm (by omega) (by omega) (by omega) (by omega) (by omega)
          (fun t ht => by omega)) (h - 1) (h + b) h (by omega) (by omega) rfl
        have r4 := reaches_to (phase_HHH (m := 2 * h) (a := h - 1) (b := h + b) (c := h)
          (k := h - 1 - b) hm (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
          (2 * h - 2 - b) (2 * h - 1) (2 * h - 1 - b) (by omega) (by omega) (by omega)
        have r5 := exit_from_b_top (m := 2 * h) (2 * h - 2 - b) (2 * h - 1 - b) hm
          (by omega) (by omega) (by rw [marked_even_iff]; omega)
          (by rw [marked_even_iff]; omega) (by rw [marked_even_iff]; omega)
        have hm0 : marked (2 * h) 0 (2 * h - 1 - b + 1) := by
          rw [marked_even_iff]; exact Or.inl ⟨by omega, by omega, by omega⟩
        simp only [hm0, ↓reduceIte] at r5
        exact reaches_to (((r1.trans r2).trans r3).trans (r4.trans r5))
          0 (2 * h - b) (2 * h - 1 - b) rfl (by omega) (by omega)
      · simp only [hcb1, ↓reduceIte]
        have r1 := reaches_to (phase_LLL (m := 2 * h) (a := 0) (b := b) (c := c) (k := h - c)
          hm (by omega) (by omega) (by omega)) (h - c) (h + b - c) h (by omega) (by omega) (by omega)
        have r2 := reaches_to (phase_LLH (m := 2 * h) (a := h - c) (b := h + b - c) (c := h)
          (k := c - b - 1) hm (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (fun t ht => by omega)) (h - c) (h - 1) (h + c - b - 1) rfl (by omega) (by omega)
        have r3 := step3_reaches (m := 2 * h) (h - c) (h - 1) (h + c - b - 1)
          (h - c) h (h + c - b - 1) (by omega) (by omega) (by omega) (by omega)
          (Or.inl ⟨by rw [marked_even_iff]; exact Or.inl ⟨by omega, by omega, by omega⟩, rfl⟩)
          (Or.inr ⟨by rw [marked_even_iff]; omega, by omega⟩)
          (Or.inl ⟨by rw [marked_even_iff]; exact Or.inl ⟨by omega, by omega, by omega⟩, rfl⟩)
        have r4 := reaches_to (phase_LHH_nodig (m := 2 * h) (a := h - c) (b := h)
          (c := h + c - b - 1) (k := b - 1) hm (by omega) (by omega) (by omega) (by omega)
          (by omega) (fun t ht => by omega))
          (h + b - c - 1) (h + b - 1) (h + c - b - 1) (by omega) (by omega) rfl
        have r5 := step3_reaches (m := 2 * h) (h + b - c - 1) (h + b - 1) (h + c - b - 1)
          (h + b - c) (h + b - 1) (h + c - b - 1) (by omega) (by omega) (by omega) (by omega)
          (Or.inr ⟨by rw [marked_even_iff]; omega, by omega⟩)
          (Or.inl ⟨by rw [marked_even_iff]; exact Or.inr ⟨by omega, by omega, by omega⟩, rfl⟩)
          (Or.inl ⟨by rw [marked_even_iff]; exact Or.inl ⟨by omega, by omega, by omega⟩, rfl⟩)
        have r6 := reaches_to (phase_LHH_nodig (m := 2 * h) (a := h + b - c) (b := h + b - 1)
          (c := h + c - b - 1) (k := c - b - 1) hm (by omega) (by omega) (by omega) (by omega)
          (by omega) (fun t ht => by omega))
          (h - 1) (h + c - 2) (h + c - b - 1) (by omega) (by omega) rfl
        have r7 := reaches_to (phase_HHH (m := 2 * h) (a := h - 1) (b := h + c - 2)
          (c := h + c - b - 1) (k := h - c + 1) hm (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega))
          (2 * h - c) (2 * h - 1) (2 * h - b) (by omega) (by omega) (by omega)
        have r8 := exit_from_b_top (m := 2 * h) (2 * h - c) (2 * h - b) hm
          (by omega) (by omega) (by rw [marked_even_iff]; omega)
          (by rw [marked_even_iff]; omega) (by rw [marked_even_iff]; omega)
        have hm0 : marked (2 * h) 0 (2 * h - b + 1) := by
          rw [marked_even_iff]; exact Or.inl ⟨by omega, by omega, by omega⟩
        simp only [hm0, ↓reduceIte] at r8
        exact reaches_to ((((r1.trans r2).trans (r3.trans r4)).trans (r5.trans r6)).trans
          (r7.trans r8)) 0 (2 * h + 1 - b) (2 * h + 1 - c) rfl (by omega) (by omega)
  simp only [hTL, ↓reduceIte]
  by_cases hBL : h ≤ b ∧ c < h
  · simp only [hBL, and_self, ↓reduceIte]
    rcases hBL with ⟨hhb, hch⟩
    by_cases h1 : b = h ∧ c = h - 1
    · rcases h1 with ⟨hb_eq, hc_eq⟩
      subst b; subst c
      simp only [and_self, ↓reduceIte]
      have r1 := reaches_to (phase_LHL_nodig (m := 2 * h) (a := 0) (b := h) (c := h - 1)
        (k := h - 1) hm (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun t ht => by omega)) (h - 1) (2 * h - 1) (h - 1) (by omega) (by omega) rfl
      have r2 := step3_reaches (m := 2 * h) (h - 1) (2 * h - 1) (h - 1) h (2 * h - 1) h
        (by omega) (by omega) (by omega) (by omega)
        (Or.inr ⟨by rw [marked_even_iff]; omega, by omega⟩)
        (Or.inl ⟨by rw [marked_even_iff]; exact Or.inl ⟨by omega, by omega, by omega⟩, rfl⟩)
        (Or.inr ⟨by rw [marked_even_iff]; omega, by omega⟩)
      have r3 := exit_from_b_top (m := 2 * h) h h hm (by omega) (by omega)
        (by rw [marked_even_iff]; omega) (by rw [marked_even_iff]; omega)
        (by rw [marked_even_iff]; omega)
      have hm0 : marked (2 * h) 0 (h + 1) := by
        rw [marked_even_iff]; exact Or.inl ⟨by omega, by omega, by omega⟩
      simp only [hm0, ↓reduceIte] at r3
      exact (r1.trans r2).trans r3
    simp only [h1, ↓reduceIte]
    by_cases h2 : b + c = 2 * h - 1
    · simp only [h2, ↓reduceIte]
      exact step3_reaches 0 b c 0 (b + 1) c hb hc (by omega) (by omega)
        (Or.inl ⟨by rw [marked_even_iff]; exact Or.inr ⟨by omega, hb, by omega⟩, rfl⟩)
        (Or.inr ⟨by rw [marked_even_iff]; omega, rfl⟩)
        (Or.inl ⟨by rw [marked_even_iff]; exact Or.inl ⟨by omega, by omega, by omega⟩, rfl⟩)
    simp only [h2, ↓reduceIte]
    by_cases h3 : b + c < 2 * h - 1
    · simp only [h3, ↓reduceIte]
      have r1 := reaches_to (phase_LHL_nodig (m := 2 * h) (a := 0) (b := b) (c := c)
        (k := 2 * h - 1 - c - b) hm (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun t ht => by omega)) (2 * h - 1 - c - b) (2 * h - 1 - c) c (by omega) (by omega) rfl
      have r2 := step3_reaches (m := 2 * h) (2 * h - 1 - c - b) (2 * h - 1 - c) c
        (2 * h - 1 - c - b) (2 * h - c) c (by omega) hc (by omega) (by omega)
        (Or.inl ⟨by rw [marked_even_iff]; exact Or.inr ⟨by omega, by omega, by omega⟩, rfl⟩)
        (Or.inr ⟨by rw [marked_even_iff]; omega, by omega⟩)
        (Or.inl ⟨by rw [marked_even_iff]; exact Or.inl ⟨by omega, by omega, by omega⟩, rfl⟩)
      have r3 := reaches_to (phase_LHL_nodig (m := 2 * h) (a := 2 * h - 1 - c - b) (b := 2 * h - c)
        (c := c) (k := c - 1) hm (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun t ht => by omega)) (2 * h - 2 - b) (2 * h - 1) c (by omega) (by omega) rfl
      have r4 := exit_from_b_top (m := 2 * h) (2 * h - 2 - b) c hm
        (by omega) (by omega) (by rw [marked_even_iff]; omega)
        (by rw [marked_even_iff]; omega) (by rw [marked_even_iff]; omega)
      have hm0 : ¬ marked (2 * h) 0 (c + 1) := by rw [marked_even_iff]; omega
      simp only [hm0, ↓reduceIte] at r4
      exact reaches_to (((r1.trans r2).trans r3).trans r4) 0 (c + 1) (2 * h - b) rfl rfl (by omega)
    simp only [h3, ↓reduceIte]
    by_cases h4 : c = h - 1
    · subst h4; simp only [↓reduceIte]
      have r1 := reaches_to (phase_LHL_nodig (m := 2 * h) (a := 0) (b := b) (c := h - 1)
        (k := 2 * h - 1 - b) hm (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun t ht => by omega)) (2 * h - 1 - b) (2 * h - 1) (h - 1) (by omega) (by omega) rfl
      have r2 := exit_from_b_top (m := 2 * h) (2 * h - 1 - b) (h - 1) hm
        (by omega) (by omega) (by rw [marked_even_iff]; omega)
        (by rw [marked_even_iff]; omega) (by rw [marked_even_iff]; omega)
      have hm0 : marked (2 * h) 0 (h - 1 + 1) := by
        rw [marked_even_iff]; exact Or.inl ⟨by omega, by omega, by omega⟩
      simp only [hm0, ↓reduceIte] at r2
      exact reaches_to (r1.trans r2) 0 h (2 * h - b) rfl (by omega) (by omega)
    · simp only [h4, ↓reduceIte]
      have r1 := reaches_to (phase_LHL_nodig (m := 2 * h) (a := 0) (b := b) (c := c)
        (k := 2 * h - 1 - b) hm (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun t ht => by omega)) (2 * h - 1 - b) (2 * h - 1) c (by omega) (by omega) rfl
      have r2 := exit_from_b_top (m := 2 * h) (2 * h - 1 - b) c hm
        (by omega) (by omega) (by rw [marked_even_iff]; omega)
        (by rw [marked_even_iff]; omega) (by rw [marked_even_iff]; omega)
      have hm0 : ¬ marked (2 * h) 0 (c + 1) := by rw [marked_even_iff]; omega
      simp only [hm0, ↓reduceIte] at r2
      exact reaches_to (r1.trans r2) 0 (c + 1) (2 * h + 1 - b) rfl rfl (by omega)
  simp only [hBL, ↓reduceIte]
  have hhb : h ≤ b := by omega
  have hhc : h ≤ c := by omega
  by_cases hbh : b = h
  · subst b; simp only [↓reduceIte]
    by_cases hch : c = h
    · subst c; simp only [↓reduceIte]
      have r1 := reaches_to (phase_LHH_nodig (m := 2 * h) (a := 0) (b := h) (c := h)
        (k := h - 1) hm (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun t ht => by omega)) (h - 1) (2 * h - 1) h (by omega) (by omega) rfl
      have r2 := exit_from_b_top (m := 2 * h) (h - 1) h hm
        (by omega) (by omega) (by rw [marked_even_iff]; omega)
        (by rw [marked_even_iff]; omega) (by rw [marked_even_iff]; omega)
      have hm0 : marked (2 * h) 0 (h + 1) := by
        rw [marked_even_iff]; exact Or.inl ⟨by omega, by omega, by omega⟩
      simp only [hm0, ↓reduceIte] at r2
      exact reaches_to (r1.trans r2) 0 (h + 1) h rfl rfl (by omega)
    simp only [hch, ↓reduceIte]
    by_cases hcm2 : c = 2 * h - 2
    · subst hcm2; simp only [↓reduceIte]
      have r1 := step3_reaches (m := 2 * h) 0 h (2 * h - 2) 1 h (2 * h - 2)
        (by omega) (by omega) (by omega) (by omega)
        (Or.inr ⟨by rw [marked_even_iff]; omega, rfl⟩)
        (Or.inl ⟨by rw [marked_even_iff]; exact Or.inr ⟨by omega, by omega, by omega⟩, rfl⟩)
        (Or.inl ⟨by rw [marked_even_iff]; exact Or.inl ⟨by omega, by omega, by omega⟩, rfl⟩)
      have r2 := reaches_to (phase_LHH_nodig (m := 2 * h) (a := 1) (b := h) (c := 2 * h - 2)
        (k := h - 2) hm (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun t ht => by omega)) (h - 1) (2 * h - 2) (2 * h - 2) (by omega) (by omega) rfl
      have r3 := reaches_to (phase_HHH (m := 2 * h) (a := h - 1) (b := 2 * h - 2) (c := 2 * h - 2)
        (k := 1) hm (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        h (2 * h - 1) (2 * h - 1) (by omega) (by omega) (by omega)
      have r4 := exit_from_b_top_c_top (m := 2 * h) h hm (by omega)
        (by rw [marked_even_iff]; omega)
      exact ((r1.trans r2).trans r3).trans r4
    · simp only [hcm2, ↓reduceIte]
      have r1 := reaches_to (phase_LHH_nodig (m := 2 * h) (a := 0) (b := h) (c := c)
        (k := 2 * h - 2 - c) hm (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun t ht => by omega)) (2 * h - 2 - c) (3 * h - 2 - c) c (by omega) (by omega) rfl
      have r2 := step3_reaches (m := 2 * h) (2 * h - 2 - c) (3 * h - 2 - c) c
        (2 * h - 1 - c) (3 * h - 2 - c) c (by omega) hc (by omega) (by omega)
        (Or.inr ⟨by rw [marked_even_iff]; omega, by omega⟩)
        (Or.inl ⟨by rw [marked_even_iff]; exact Or.inr ⟨by omega, by omega, by omega⟩, rfl⟩)
        (Or.inl ⟨by rw [marked_even_iff]; exact Or.inl ⟨by omega, by omega, by omega⟩, rfl⟩)
      have r3 := reaches_to (phase_LHH_nodig (m := 2 * h) (a := 2 * h - 1 - c) (b := 3 * h - 2 - c)
        (c := c) (k := c - h) hm (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun t ht => by omega)) (h - 1) (2 * h - 2) c (by omega) (by omega) rfl
      have r4 := reaches_to (phase_HHH (m := 2 * h) (a := h - 1) (b := 2 * h - 2) (c := c)
        (k := 1) hm (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        h (2 * h - 1) (c + 1) (by omega) (by omega) rfl
      have r5 := exit_from_b_top (m := 2 * h) h (c + 1) hm
        (by omega) (by omega) (by rw [marked_even_iff]; omega)
        (by rw [marked_even_iff]; omega) (by rw [marked_even_iff]; omega)
      have hm0 : marked (2 * h) 0 (c + 1 + 1) := by
        rw [marked_even_iff]; exact Or.inl ⟨by omega, by omega, by omega⟩
      simp only [hm0, ↓reduceIte] at r5
      exact reaches_to (((r1.trans r2).trans r3).trans (r4.trans r5)) 0 (c + 2) (h + 1) rfl (by omega) rfl
  simp only [hbh, ↓reduceIte]
  by_cases hhp1 : b = h + 1 ∧ c = h
  · rcases hhp1 with ⟨hb_eq, hc_eq⟩
    subst b; subst c
    simp only [and_self, ↓reduceIte]
    have r1 := reaches_to (phase_LHH_nodig (m := 2 * h) (a := 0) (b := h + 1) (c := h)
      (k := h - 2) hm (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun t ht => by omega)) (h - 2) (2 * h - 1) h (by omega) (by omega) rfl
    have r2 := exit_from_b_top (m := 2 * h) (h - 2) h hm
      (by omega) (by omega) (by rw [marked_even_iff]; omega)
      (by rw [marked_even_iff]; omega) (by rw [marked_even_iff]; omega)
    have hm0 : marked (2 * h) 0 (h + 1) := by
      rw [marked_even_iff]; exact Or.inl ⟨by omega, by omega, by omega⟩
    simp only [hm0, ↓reduceIte] at r2
    exact reaches_to (r1.trans r2) 0 (h + 1) (h - 1) rfl rfl (by omega)
  simp only [hhp1, ↓reduceIte]
  by_cases hclt : c + 1 < b
  · simp only [hclt, ↓reduceIte]
    have r1 := reaches_to (phase_LHH_nodig (m := 2 * h) (a := 0) (b := b) (c := c)
      (k := 2 * h - 1 - b) hm (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun t ht => by omega)) (2 * h - 1 - b) (2 * h - 1) c (by omega) (by omega) rfl
    have r2 := exit_from_b_top (m := 2 * h) (2 * h - 1 - b) c hm
      (by omega) (by omega) (by rw [marked_even_iff]; omega)
      (by rw [marked_even_iff]; omega) (by rw [marked_even_iff]; omega)
    have hm0 : marked (2 * h) 0 (c + 1) := by
      rw [marked_even_iff]; exact Or.inl ⟨by omega, by omega, by omega⟩
    simp only [hm0, ↓reduceIte] at r2
    exact reaches_to (r1.trans r2) 0 (c + 1) (2 * h - b) rfl rfl (by omega)
  · simp only [hclt, ↓reduceIte]
    have r1 := reaches_to (phase_LHH_nodig (m := 2 * h) (a := 0) (b := b) (c := c)
      (k := 2 * h - 2 - c) hm (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun t ht => by omega)) (2 * h - 2 - c) (b + (2 * h - 2 - c)) c (by omega) rfl rfl
    have r2 := step3_reaches (m := 2 * h) (2 * h - 2 - c) (b + (2 * h - 2 - c)) c
      (2 * h - 1 - c) (b + (2 * h - 2 - c)) c (by omega) hc (by omega) (by omega)
      (Or.inr ⟨by rw [marked_even_iff]; omega, by omega⟩)
      (Or.inl ⟨by rw [marked_even_iff]; exact Or.inr ⟨by omega, by omega, by omega⟩, rfl⟩)
      (Or.inl ⟨by rw [marked_even_iff]; exact Or.inl ⟨by omega, by omega, by omega⟩, rfl⟩)
    have r3 := reaches_to (phase_LHH_nodig (m := 2 * h) (a := 2 * h - 1 - c)
      (b := b + (2 * h - 2 - c)) (c := c) (k := c + 1 - b) hm (by omega) (by omega) (by omega)
      (by omega) (by omega) (fun t ht => by omega))
      (2 * h - b) (2 * h - 1) c (by omega) (by omega) rfl
    have r4 := exit_from_b_top (m := 2 * h) (2 * h - b) c hm
      (by omega) (by omega) (by rw [marked_even_iff]; omega)
      (by rw [marked_even_iff]; omega) (by rw [marked_even_iff]; omega)
    have hm0 : marked (2 * h) 0 (c + 1) := by
      rw [marked_even_iff]; exact Or.inl ⟨by omega, by omega, by omega⟩
    simp only [hm0, ↓reduceIte] at r4
    exact reaches_to (((r1.trans r2).trans r3).trans r4) 0 (c + 1) (2 * h + 1 - b) rfl rfl (by omega)

/-! ### Section 3: Complete Proof of `main_even` for `m = 2 * h` (`h ≥ 3`) -/

def ReachesE (h : ℕ) (p q : ℕ × ℕ) : Prop :=
  ∃ n : ℕ, (R_even h)^[n] p = q

theorem ReachesE.refl {h : ℕ} (p : ℕ × ℕ) : ReachesE h p p := ⟨0, rfl⟩

theorem ReachesE.trans {h : ℕ} {p q r : ℕ × ℕ}
    (h1 : ReachesE h p q) (h2 : ReachesE h q r) : ReachesE h p r := by
  rcases h1 with ⟨n1, hn1⟩
  rcases h2 with ⟨n2, hn2⟩
  exact ⟨n2 + n1, by rw [Function.iterate_add_apply, hn1, hn2]⟩

theorem ReachesE.of_step {h : ℕ} (p : ℕ × ℕ) : ReachesE h p (R_even h p) := ⟨1, rfl⟩

theorem ReachesE.of_step_eq {h : ℕ} {p q : ℕ × ℕ} (heq : R_even h p = q) :
    ReachesE h p q := ⟨1, by simpa using heq⟩

theorem reaches_of_reachesE {h : ℕ} (hh : 3 ≤ h) {p q : ℕ × ℕ}
    (hb : p.1 < 2 * h) (hc : p.2 < 2 * h) (hr : ReachesE h p q) :
    Reaches (2 * h) (mkState (2 * h) 0 p.1 p.2) (mkState (2 * h) 0 q.1 q.2) := by
  rcases hr with ⟨n, rfl⟩
  induction n generalizing p with
  | zero => exact Reaches.refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have hlt := R_even_lt hh hb hc
    exact (reaches_R_even hh p.1 p.2 hb hc).trans (ih hlt.1 hlt.2)

/-- Fast helper for evaluating `R_even h (b, c)` by explicit `if` elimination. -/
theorem R_even_b0_c0 {h : ℕ} : R_even h (0, 0) = (0, 1) := by
  unfold R_even; simp

theorem R_even_b0_L {h : ℕ} (c : ℕ) (hc0 : 1 ≤ c) (hch : c < h) : R_even h (0, c) = (c, 1) := by
  unfold R_even; dsimp
  rw [if_neg (by omega), if_pos hch]

theorem R_even_b0_H {h : ℕ} (c : ℕ) (hch : h ≤ c) (hh : 3 ≤ h) :
    R_even h (0, c) = (c, 0) := by
  unfold R_even; dsimp
  rw [if_neg (by omega), if_neg (by omega)]

theorem R_even_c0_top {h : ℕ} (hh : 3 ≤ h) : R_even h (2 * h - 1, 0) = (0, 0) := by
  unfold R_even; dsimp
  rw [if_neg (by omega), if_pos rfl]

theorem R_even_c0 {h : ℕ} (b : ℕ) (hb0 : 1 ≤ b) (hbm : b < 2 * h - 1) :
    R_even h (b, 0) = (1, b + 1) := by
  unfold R_even; dsimp
  rw [if_neg (by omega), if_neg (by omega)]

theorem R_even_cm1_L {h : ℕ} (b : ℕ) (hb0 : 1 ≤ b) (hbh : b < h) (hh : 3 ≤ h) :
    R_even h (b, 2 * h - 1) = (b, 0) := by
  unfold R_even; dsimp
  rw [if_neg (by omega), if_neg (by omega), if_pos rfl, if_pos hbh]

theorem R_even_cm1_H {h : ℕ} (b : ℕ) (hbh : h ≤ b) (hh : 3 ≤ h) :
    R_even h (b, 2 * h - 1) = (0, 2 * h + 1 - b) := by
  unfold R_even; dsimp
  rw [if_neg (by omega), if_neg (by omega), if_pos rfl, if_neg (by omega)]

theorem R_even_TR_bot {h : ℕ} (hh : 3 ≤ h) (c : ℕ) (hch : h ≤ c) (hcm : c < 2 * h - 1) :
    R_even h (h - 1, c) = (h, c) := by
  unfold R_even; dsimp
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos ⟨by omega, hch⟩, if_pos rfl]

theorem R_even_TR_int {h : ℕ} (hh : 3 ≤ h) (b c : ℕ) (hb0 : 1 ≤ b) (hbh : b < h - 1)
    (hch : h ≤ c) (hcm : c < 2 * h - 1) :
    R_even h (b, c) = (b + 1, c + 1) := by
  unfold R_even; dsimp
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos ⟨by omega, hch⟩, if_neg (by omega)]

theorem R_even_TL_1le2 {h : ℕ} (hh : 3 ≤ h) (c : ℕ) (hc0 : 1 ≤ c) (hc2 : c ≤ 2) :
    R_even h (1, c) = (2 * h - 1, 2 * h - c) := by
  unfold R_even; dsimp
  rw [if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos ⟨by omega, by omega⟩, if_pos hc2]

theorem R_even_TL_1ge3 {h : ℕ} (hh : 3 ≤ h) (c : ℕ) (hc3 : 3 ≤ c) (hch : c < h) :
    R_even h (1, c) = (0, 2 * h + 2 - c) := by
  unfold R_even; dsimp
  rw [if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos ⟨by omega, by omega⟩, if_neg (by omega)]

theorem R_even_TL_c1 {h : ℕ} (hh : 3 ≤ h) (b : ℕ) (hb2 : 2 ≤ b) (hbh : b < h) :
    R_even h (b, 1) = (2 * h - 1 - b, 2 * h - 1) := by
  unfold R_even; dsimp
  rw [if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos ⟨hbh, by omega⟩, if_neg (by omega)]

theorem R_even_TL_lt {h : ℕ} (hh : 3 ≤ h) (b c : ℕ) (hc2 : 2 ≤ c) (hcb : c < b) (hbh : b < h) :
    R_even h (b, c) = (2 * h - b, 2 * h - c) := by
  unfold R_even; dsimp
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos ⟨by omega, by omega⟩, if_neg (by omega),
    if_neg (by omega), if_pos hcb]

theorem R_even_TL_22 {h : ℕ} (hh : 3 ≤ h) :
    R_even h (2, 2) = (2 * h - 2, 2 * h - 1) := by
  unfold R_even; dsimp
  rw [if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, by omega⟩]

theorem R_even_TL_bb {h : ℕ} (hh : 3 ≤ h) (b : ℕ) (hb3 : 3 ≤ b) (hbh : b < h) :
    R_even h (b, b) = (2 * h + 1 - b, 2 * h + 1 - b) := by
  unfold R_even; dsimp
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos ⟨by omega, by omega⟩, if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_pos rfl, if_neg (by omega)]

theorem R_even_TL_b1 {h : ℕ} (hh : 3 ≤ h) (b : ℕ) (hb2 : 2 ≤ b) (hbh : b + 1 < h) :
    R_even h (b, b + 1) = (2 * h - b, 2 * h - 1 - b) := by
  unfold R_even; dsimp
  rw [if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos ⟨by omega, hbh⟩, if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem R_even_TL_gt2 {h : ℕ} (hh : 3 ≤ h) (b c : ℕ) (hb2 : 2 ≤ b) (hbc : b + 2 ≤ c) (hch : c < h) :
    R_even h (b, c) = (2 * h + 1 - b, 2 * h + 1 - c) := by
  unfold R_even; dsimp
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos ⟨by omega, by omega⟩, if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem R_even_BL_h_hm1 {h : ℕ} (hh : 3 ≤ h) :
    R_even h (h, h - 1) = (h + 1, h + 1) := by
  unfold R_even; dsimp
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, by omega⟩, if_pos ⟨rfl, rfl⟩]

theorem R_even_BL_diag {h : ℕ} (hh : 3 ≤ h) (b c : ℕ) (hhb : h < b) (hbm : b < 2 * h)
    (hc0 : 1 ≤ c) (hsum : b + c = 2 * h - 1) :
    R_even h (b, c) = (b + 1, c) := by
  unfold R_even; dsimp
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, by omega⟩,
    if_neg (by omega), if_pos hsum]

theorem R_even_BL_lt {h : ℕ} (hh : 3 ≤ h) (b c : ℕ) (hhb : h ≤ b) (hc0 : 1 ≤ c)
    (hsum : b + c < 2 * h - 1) :
    R_even h (b, c) = (c + 1, 2 * h - b) := by
  unfold R_even; dsimp
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_pos ⟨hhb, by omega⟩,
    if_neg (by omega), if_neg (by omega), if_pos hsum]

theorem R_even_BL_gt_hm1 {h : ℕ} (hh : 3 ≤ h) (b : ℕ) (hhb : h < b) (hbm : b < 2 * h) :
    R_even h (b, h - 1) = (h, 2 * h - b) := by
  unfold R_even; dsimp
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, by omega⟩,
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem R_even_BL_gt {h : ℕ} (hh : 3 ≤ h) (b c : ℕ) (hhb : h < b) (hbm : b < 2 * h)
    (hc0 : 1 ≤ c) (hch : c < h - 1) (hsum : 2 * h - 1 < b + c) :
    R_even h (b, c) = (c + 1, 2 * h + 1 - b) := by
  unfold R_even; dsimp
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, by omega⟩,
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem R_even_BR_hh {h : ℕ} (hh : 3 ≤ h) : R_even h (h, h) = (h + 1, h) := by
  unfold R_even; dsimp
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl, if_pos rfl]

theorem R_even_BR_hm2 {h : ℕ} (hh : 3 ≤ h) : R_even h (h, 2 * h - 2) = (0, h + 2) := by
  unfold R_even; dsimp
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos rfl, if_neg (by omega), if_pos rfl]

theorem R_even_BR_h {h : ℕ} (hh : 3 ≤ h) (c : ℕ) (hch : h < c) (hcm : c < 2 * h - 2) :
    R_even h (h, c) = (c + 2, h + 1) := by
  unfold R_even; dsimp
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos rfl, if_neg (by omega), if_neg (by omega)]

theorem R_even_BR_hp1_h {h : ℕ} (hh : 3 ≤ h) : R_even h (h + 1, h) = (h + 1, h - 1) := by
  unfold R_even; dsimp
  rw [if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos ⟨rfl, rfl⟩]

theorem R_even_BR_lt {h : ℕ} (hh : 3 ≤ h) (b c : ℕ) (hhc : h ≤ c) (hclt : c + 1 < b) (hbm : b < 2 * h) :
    R_even h (b, c) = (c + 1, 2 * h - b) := by
  unfold R_even; dsimp
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_pos hclt]

theorem R_even_BR_ge {h : ℕ} (hh : 3 ≤ h) (b c : ℕ) (hhb : h < b) (hbm : b < 2 * h)
    (hhc : h ≤ c) (hcm : c < 2 * h - 1) (hge : b ≤ c + 1) (hne : ¬ (b = h + 1 ∧ c = h)) :
    R_even h (b, c) = (c + 1, 2 * h + 1 - b) := by
  unfold R_even; dsimp
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg hne, if_neg (by omega)]

/-! #### Macro-Lemmas on `R_even` -/

theorem even_TR_climb {h : ℕ} (hh : 3 ≤ h) :
    ∀ k b c : ℕ, 1 ≤ b → b + k < h → h ≤ c → c + k < 2 * h →
      ReachesE h (b, c) (b + k, c + k) := by
  intro k
  induction k with
  | zero => intro b c _ _ _ _; exact ReachesE.refl _
  | succ k ih =>
    intro b c hb0 hbk hch hck
    have h1 := ReachesE.of_step_eq (R_even_TR_int hh b c hb0 (by omega) hch (by omega))
    have h2 := ih (b + 1) (c + 1) (by omega) (by omega) (by omega) (by omega)
    rw [show b + 1 + k = b + (k + 1) by omega, show c + 1 + k = c + (k + 1) by omega] at h2
    exact h1.trans h2

theorem even_spine_step2 {h r j : ℕ} (hh : 3 ≤ h)
    (hr0 : h + 1 ≤ r) (hrm : r < 2 * h)
    (hj0 : 2 * h - r + 1 ≤ j) (hj1 : j + 4 ≤ r) :
    ReachesE h (r, j) (r, j + 2) := by
  by_cases hjL : j ≤ h - 2
  · have s1 := ReachesE.of_step_eq (R_even_BL_gt hh r j (by omega) hrm (by omega) (by omega) (by omega))
    have s2 := ReachesE.of_step_eq (R_even_TL_lt hh (j + 1) (2 * h + 1 - r) (by omega) (by omega) (by omega))
    have s3 := ReachesE.of_step_eq (R_even_BR_ge hh (2 * h - (j + 1)) (r - 1) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega))
    rw [show 2 * h - (2 * h + 1 - r) = r - 1 by omega] at s2
    rw [show r - 1 + 1 = r by omega, show 2 * h + 1 - (2 * h - (j + 1)) = j + 2 by omega] at s3
    exact (s1.trans s2).trans s3
  by_cases hjhm1 : j = h - 1
  · subst j
    have s1 := ReachesE.of_step_eq (R_even_BL_gt_hm1 hh r (by omega) hrm)
    have s2 := ReachesE.of_step_eq (R_even_BL_lt hh h (2 * h - r) le_rfl (by omega) (by omega))
    rw [show 2 * h - h = h by omega] at s2
    have s3 := even_TR_climb hh (r - h - 2) (2 * h - r + 1) h
      (by omega) (by omega) le_rfl (by omega)
    rw [show 2 * h - r + 1 + (r - h - 2) = h - 1 by omega,
      show h + (r - h - 2) = r - 2 by omega] at s3
    have s4 := ReachesE.of_step_eq (R_even_TR_bot hh (r - 2) (by omega) (by omega))
    have s5 := ReachesE.of_step_eq (R_even_BR_h hh (r - 2) (by omega) (by omega))
    rw [show r - 2 + 2 = r by omega] at s5
    rw [show h - 1 + 2 = h + 1 by omega]
    exact (((s1.trans s2).trans s3).trans s4).trans s5
  · -- h <= j <= r - 4
    have s1 := ReachesE.of_step_eq (R_even_BR_lt hh r j (by omega) (by omega) hrm)
    have s2 := ReachesE.of_step_eq (R_even_BL_lt hh (j + 1) (2 * h - r) (by omega) (by omega) (by omega))
    have s3 := ReachesE.of_step_eq (R_even_TL_gt2 hh (2 * h - r + 1) (2 * h - (j + 1)) (by omega) (by omega) (by omega))
    rw [show 2 * h + 1 - (2 * h - r + 1) = r by omega,
      show 2 * h + 1 - (2 * h - (j + 1)) = j + 2 by omega] at s3
    exact (s1.trans s2).trans s3

theorem even_spine_climb {h r : ℕ} (hh : 3 ≤ h) (hr0 : h + 1 ≤ r) (hrm : r < 2 * h) :
    ∀ k j : ℕ, 2 * h - r + 1 ≤ j → j + 2 * k ≤ r - 2 →
      ReachesE h (r, j) (r, j + 2 * k) := by
  intro k
  induction k with
  | zero => intro j _ _; simpa using ReachesE.refl _
  | succ k ih =>
    intro j hj0 hjk
    have h1 := even_spine_step2 hh hr0 hrm hj0 (by omega)
    have h2 := ih (j + 2) (by omega) (by omega)
    rw [show j + 2 + 2 * k = j + 2 * (k + 1) by omega] at h2
    exact h1.trans h2

theorem even_spine_exit_r3 {h r : ℕ} (hh : 3 ≤ h) (hr0 : h + 2 ≤ r) (hrm : r < 2 * h) :
    ReachesE h (r, r - 3) (if r = h + 2 then (h, h) else (r - 1, r - 2)) := by
  by_cases hr2 : r = h + 2
  · subst r
    simp only [↓reduceIte, show h + 2 - 3 = h - 1 by omega]
    have s1 := ReachesE.of_step_eq (R_even_BL_gt_hm1 hh (h + 2) (by omega) (by omega))
    rw [show 2 * h - (h + 2) = h - 2 by omega] at s1
    have s2 := ReachesE.of_step_eq (R_even_BL_lt hh h (h - 2) le_rfl (by omega) (by omega))
    rw [show h - 2 + 1 = h - 1 by omega, show 2 * h - h = h by omega] at s2
    have s3 := ReachesE.of_step_eq (R_even_TR_bot hh h le_rfl (by omega))
    exact (s1.trans s2).trans s3
  · simp only [hr2, ↓reduceIte]
    have s1 := ReachesE.of_step_eq (R_even_BR_lt hh r (r - 3) (by omega) (by omega) hrm)
    rw [show r - 3 + 1 = r - 2 by omega] at s1
    have s2 := ReachesE.of_step_eq (R_even_BL_lt hh (r - 2) (2 * h - r) (by omega) (by omega) (by omega))
    rw [show 2 * h - (r - 2) = 2 * h - r + 2 by omega] at s2
    have s3 := ReachesE.of_step_eq (R_even_TL_b1 hh (2 * h - r + 1) (by omega) (by omega))
    rw [show 2 * h - r + 1 + 1 = 2 * h - r + 2 by omega] at s3
    rw [show 2 * h - (2 * h - r + 1) = r - 1 by omega,
      show 2 * h - 1 - (2 * h - r + 1) = r - 2 by omega] at s3
    exact (s1.trans s2).trans s3

theorem even_spine_exit_r2 {h r : ℕ} (hh : 3 ≤ h) (hr0 : h + 1 ≤ r) (hrm : r < 2 * h) :
    ReachesE h (r, r - 2) (if r = 2 * h - 1 then (0, 3) else (r, r)) := by
  by_cases hr1 : r = h + 1
  · subst r
    simp only [show ¬ h + 1 = 2 * h - 1 by omega, ↓reduceIte, show h + 1 - 2 = h - 1 by omega]
    have s1 := ReachesE.of_step_eq (R_even_BL_gt_hm1 hh (h + 1) (by omega) (by omega))
    rw [show 2 * h - (h + 1) = h - 1 by omega] at s1
    have s2 := ReachesE.of_step_eq (R_even_BL_h_hm1 hh)
    exact s1.trans s2
  have s1 := ReachesE.of_step_eq (R_even_BR_lt hh r (r - 2) (by omega) (by omega) hrm)
  rw [show r - 2 + 1 = r - 1 by omega] at s1
  have s2 := ReachesE.of_step_eq (R_even_BL_diag hh (r - 1) (2 * h - r) (by omega) (by omega) (by omega) (by omega))
  rw [show r - 1 + 1 = r by omega] at s2
  have s3 := ReachesE.of_step_eq (R_even_BL_gt hh r (2 * h - r) (by omega) hrm (by omega) (by omega) (by omega))
  rw [show 2 * h - r + 1 = 2 * h + 1 - r by omega] at s3
  by_cases hrm1 : r = 2 * h - 1
  · subst r
    simp only [↓reduceIte]
    rw [show 2 * h + 1 - (2 * h - 1) = 2 by omega] at s3
    have s4 := ReachesE.of_step_eq (R_even_TL_22 hh)
    have s5 := ReachesE.of_step_eq (R_even_cm1_H (2 * h - 2) (by omega) hh)
    rw [show 2 * h + 1 - (2 * h - 2) = 3 by omega] at s5
    exact (((s1.trans s2).trans s3).trans s4).trans s5
  · simp only [hrm1, ↓reduceIte]
    have s4 := ReachesE.of_step_eq (R_even_TL_bb hh (2 * h + 1 - r) (by omega) (by omega))
    rw [show 2 * h + 1 - (2 * h + 1 - r) = r by omega] at s4
    exact ((s1.trans s2).trans s3).trans s4

/-- Landmark descent: `(r, r - 1)` reaches `(h, h)` for all `h + 2 ≤ r < 2 * h`. -/
theorem even_D1_to_hh {h : ℕ} (hh : 3 ≤ h) :
    ∀ k : ℕ, h + 2 + k < 2 * h → ReachesE h (h + 2 + k, h + 1 + k) (h, h) := by
  intro k
  induction k with
  | zero =>
    intro hk
    have s1 := ReachesE.of_step_eq (R_even_BR_ge hh (h + 2 + 0) (h + 1 + 0) (by omega) hk
      (by omega) (by omega) (by omega) (by omega))
    rw [show h + 1 + 0 + 1 = h + 2 by omega,
      show 2 * h + 1 - (h + 2 + 0) = h - 1 by omega] at s1
    have s2 := even_spine_exit_r3 hh (r := h + 2) (by omega) (by omega)
    simp only [↓reduceIte, show h + 2 - 3 = h - 1 by omega] at s2
    exact s1.trans s2
  | succ k ih =>
    intro hk
    set r := h + 2 + (k + 1)
    have s1 := ReachesE.of_step_eq (R_even_BR_ge hh r (r - 1) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega))
    rw [show r - 1 + 1 = r by omega] at s1
    have s2 := even_spine_climb hh (r := r) (by omega) (by omega) (k + 1) (2 * h + 1 - r)
      (by omega) (by omega)
    rw [show 2 * h + 1 - r + 2 * (k + 1) = r - 3 by omega] at s2
    have s3 := even_spine_exit_r3 hh (r := r) (by omega) (by omega)
    simp only [show ¬ r = h + 2 by omega, ↓reduceIte,
      show r - 1 = h + 2 + k by omega, show r - 2 = h + 1 + k by omega] at s3
    have s4 := ih (by omega)
    rw [show r - 1 = h + 1 + (k + 1) by omega] at s1
    exact ((s1.trans s2).trans s3).trans s4

theorem even_hp1_h_to_hp1 {h : ℕ} (hh : 3 ≤ h) :
    ReachesE h (h + 1, h) (h + 1, h + 1) := by
  have s1 := ReachesE.of_step_eq (R_even_BR_hp1_h hh)
  have s2 := ReachesE.of_step_eq (R_even_BL_gt_hm1 hh (h + 1) (by omega) (by omega))
  rw [show 2 * h - (h + 1) = h - 1 by omega] at s2
  have s3 := ReachesE.of_step_eq (R_even_BL_h_hm1 hh)
  exact (s1.trans s2).trans s3

theorem even_hh_to_hp1 {h : ℕ} (hh : 3 ≤ h) :
    ReachesE h (h, h) (h + 1, h + 1) :=
  (ReachesE.of_step_eq (R_even_BR_hh hh)).trans (even_hp1_h_to_hp1 hh)

/-- Landmark ascent: `(r, r)` reaches `(0, 3)` for all `h + 1 ≤ r ≤ 2 * h - 2`. -/
theorem even_D0_to_03 {h : ℕ} (hh : 3 ≤ h) :
    ∀ d r : ℕ, h + 1 ≤ r → r ≤ 2 * h - 2 → 2 * h - 2 - r = d →
      ReachesE h (r, r) (0, 3) := by
  intro d
  induction d with
  | zero =>
    intro r hr1 hr2 hd
    have hr : r = 2 * h - 2 := by omega
    subst r
    have s1 := ReachesE.of_step_eq (R_even_BR_ge hh (2 * h - 2) (2 * h - 2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    rw [show 2 * h - 2 + 1 = 2 * h - 1 by omega,
      show 2 * h + 1 - (2 * h - 2) = 3 by omega] at s1
    have s2 := even_spine_climb hh (r := 2 * h - 1) (by omega) (by omega) (h - 3) 3
      (by omega) (by omega)
    rw [show 3 + 2 * (h - 3) = (2 * h - 1) - 2 by omega] at s2
    have s3 := even_spine_exit_r2 hh (r := 2 * h - 1) (by omega) (by omega)
    simp only [↓reduceIte] at s3
    exact (s1.trans s2).trans s3
  | succ d ih =>
    intro r hr1 hr2 hd
    have s1 := ReachesE.of_step_eq (R_even_BR_ge hh r r
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    have s2 := even_spine_climb hh (r := r + 1) (by omega) (by omega) (r - h - 1) (2 * h + 1 - r)
      (by omega) (by omega)
    rw [show 2 * h + 1 - r + 2 * (r - h - 1) = (r + 1) - 2 by omega] at s2
    have s3 := even_spine_exit_r2 hh (r := r + 1) (by omega) (by omega)
    simp only [show ¬ r + 1 = 2 * h - 1 by omega, ↓reduceIte] at s3
    have s4 := ih (r + 1) (by omega) (by omega) (by omega)
    exact ((s1.trans s2).trans s3).trans s4

theorem even_D0_all_to_Lambda {h : ℕ} (hh : 3 ≤ h) (r : ℕ) (hr0 : h ≤ r) (hrm : r < 2 * h) :
    ∃ c' < 2 * h, ReachesE h (r, r) (0, c') := by
  by_cases hrh : r = h
  · subst r
    exact ⟨3, by omega, (even_hh_to_hp1 hh).trans (even_D0_to_03 hh _ (h + 1) le_rfl (by omega) rfl)⟩
  by_cases hrt : r = 2 * h - 1
  · subst r
    have s1 := ReachesE.of_step_eq (R_even_cm1_H (2 * h - 1) (by omega) hh)
    rw [show 2 * h + 1 - (2 * h - 1) = 2 by omega] at s1
    exact ⟨2, by omega, s1⟩
  · exact ⟨3, by omega, even_D0_to_03 hh _ r (by omega) (by omega) rfl⟩

theorem even_D1_all_to_Lambda {h : ℕ} (hh : 3 ≤ h) (r : ℕ) (hr0 : h + 1 ≤ r) (hrm : r < 2 * h) :
    ∃ c' < 2 * h, ReachesE h (r, r - 1) (0, c') := by
  by_cases hr1 : r = h + 1
  · subst r
    rw [show h + 1 - 1 = h by omega]
    exact ⟨3, by omega, (even_hp1_h_to_hp1 hh).trans (even_D0_to_03 hh _ (h + 1) le_rfl (by omega) rfl)⟩
  · have s1 := even_D1_to_hh hh (r - h - 2) (by omega)
    rw [show h + 2 + (r - h - 2) = r by omega, show h + 1 + (r - h - 2) = r - 1 by omega] at s1
    exact ⟨3, by omega, (s1.trans (even_hh_to_hp1 hh)).trans
      (even_D0_to_03 hh _ (h + 1) le_rfl (by omega) rfl)⟩

theorem even_spine_to_Lambda {h : ℕ} (hh : 3 ≤ h) (r j : ℕ)
    (hr0 : h + 1 ≤ r) (hrm : r < 2 * h)
    (hj0 : 2 * h - r + 1 ≤ j) (hj1 : j ≤ r - 2) :
    ∃ c' < 2 * h, ReachesE h (r, j) (0, c') := by
  by_cases hpar : (r - 2 - j) % 2 = 0
  · have s1 := even_spine_climb hh hr0 hrm ((r - 2 - j) / 2) j hj0 (by omega)
    rw [show j + 2 * ((r - 2 - j) / 2) = r - 2 by omega] at s1
    have s2 := even_spine_exit_r2 hh hr0 hrm
    by_cases hrt : r = 2 * h - 1
    · subst r
      simp only [↓reduceIte] at s2
      exact ⟨3, by omega, s1.trans s2⟩
    · simp only [hrt, ↓reduceIte] at s2
      rcases even_D0_all_to_Lambda hh r (by omega) hrm with ⟨c', hc', s3⟩
      exact ⟨c', hc', (s1.trans s2).trans s3⟩
  · have s1 := even_spine_climb hh hr0 hrm ((r - 3 - j) / 2) j hj0 (by omega)
    rw [show j + 2 * ((r - 3 - j) / 2) = r - 3 by omega] at s1
    have s2 := even_spine_exit_r3 hh (by omega) hrm
    by_cases hr2 : r = h + 2
    · subst r
      simp only [↓reduceIte] at s2
      rcases even_D0_all_to_Lambda hh h le_rfl (by omega) with ⟨c', hc', s3⟩
      exact ⟨c', hc', (s1.trans s2).trans s3⟩
    · simp only [hr2, ↓reduceIte] at s2
      rcases even_D1_all_to_Lambda hh (r - 1) (by omega) (by omega) with ⟨c', hc', s3⟩
      rw [show r - 1 - 1 = r - 2 by omega] at s3
      exact ⟨c', hc', (s1.trans s2).trans s3⟩

theorem even_wedge_to_Lambda {h : ℕ} (hh : 3 ≤ h) (b c : ℕ)
    (hb0 : h + 1 ≤ b) (hbm : b < 2 * h)
    (hc0 : 2 * h - b + 1 ≤ c) (hc1 : c ≤ b) :
    ∃ c' < 2 * h, ReachesE h (b, c) (0, c') := by
  by_cases hcb : c = b
  · subst c; exact even_D0_all_to_Lambda hh b (by omega) hbm
  by_cases hcb1 : c = b - 1
  · subst c; exact even_D1_all_to_Lambda hh b hb0 hbm
  · exact even_spine_to_Lambda hh b c hb0 hbm hc0 (by omega)

theorem even_BR_to_Lambda {h : ℕ} (hh : 3 ≤ h) (b c : ℕ)
    (hb0 : h ≤ b) (hbm : b < 2 * h) (hc0 : h ≤ c) (hcm : c < 2 * h) :
    ∃ c' < 2 * h, ReachesE h (b, c) (0, c') := by
  by_cases hct : c = 2 * h - 1
  · subst c
    exact ⟨2 * h + 1 - b, by omega, ReachesE.of_step_eq (R_even_cm1_H b hb0 hh)⟩
  by_cases hbh : b = h
  · subst b
    by_cases hch : c = h
    · subst c; exact even_D0_all_to_Lambda hh h le_rfl (by omega)
    by_cases hcm2 : c = 2 * h - 2
    · subst c; exact ⟨h + 2, by omega, ReachesE.of_step_eq (R_even_BR_hm2 hh)⟩
    · have s1 := ReachesE.of_step_eq (R_even_BR_h hh c (by omega) (by omega))
      rcases even_wedge_to_Lambda hh (c + 2) (h + 1) (by omega) (by omega)
        (by omega) (by omega) with ⟨c', hc', s2⟩
      exact ⟨c', hc', s1.trans s2⟩
  by_cases hcb : c ≤ b
  · exact even_wedge_to_Lambda hh b c (by omega) hbm (by omega) hcb
  · have s1 := ReachesE.of_step_eq (R_even_BR_ge hh b c (by omega) hbm hc0 (by omega)
      (by omega) (by omega))
    rcases even_wedge_to_Lambda hh (c + 1) (2 * h + 1 - b)
      (by omega) (by omega) (by omega) (by omega) with ⟨c', hc', s2⟩
    exact ⟨c', hc', s1.trans s2⟩

theorem even_TL_to_Lambda {h : ℕ} (hh : 3 ≤ h) (b c : ℕ)
    (hb0 : 1 ≤ b) (hbh : b < h) (hc0 : 1 ≤ c) (hch : c < h) :
    ∃ c' < 2 * h, ReachesE h (b, c) (0, c') := by
  by_cases hb1 : b = 1
  · subst b
    by_cases hc2 : c ≤ 2
    · have s1 := ReachesE.of_step_eq (R_even_TL_1le2 hh c hc0 hc2)
      rcases even_BR_to_Lambda hh (2 * h - 1) (2 * h - c) (by omega) (by omega) (by omega) (by omega) with ⟨c', hc', s2⟩
      exact ⟨c', hc', s1.trans s2⟩
    · exact ⟨2 * h + 2 - c, by omega, ReachesE.of_step_eq (R_even_TL_1ge3 hh c (by omega) hch)⟩
  by_cases hc1 : c = 1
  · subst c
    have s1 := ReachesE.of_step_eq (R_even_TL_c1 hh b (by omega) hbh)
    rcases even_BR_to_Lambda hh (2 * h - 1 - b) (2 * h - 1) (by omega) (by omega) (by omega) (by omega) with ⟨c', hc', s2⟩
    exact ⟨c', hc', s1.trans s2⟩
  by_cases hcb : c < b
  · have s1 := ReachesE.of_step_eq (R_even_TL_lt hh b c (by omega) hcb hbh)
    rcases even_BR_to_Lambda hh (2 * h - b) (2 * h - c) (by omega) (by omega) (by omega) (by omega) with ⟨c', hc', s2⟩
    exact ⟨c', hc', s1.trans s2⟩
  by_cases hce : c = b
  · subst c
    by_cases hb2 : b = 2
    · subst b
      have s1 := ReachesE.of_step_eq (R_even_TL_22 hh)
      rcases even_BR_to_Lambda hh (2 * h - 2) (2 * h - 1) (by omega) (by omega) (by omega) (by omega) with ⟨c', hc', s2⟩
      exact ⟨c', hc', s1.trans s2⟩
    · have s1 := ReachesE.of_step_eq (R_even_TL_bb hh b (by omega) hbh)
      rcases even_BR_to_Lambda hh (2 * h + 1 - b) (2 * h + 1 - b) (by omega) (by omega) (by omega) (by omega) with ⟨c', hc', s2⟩
      exact ⟨c', hc', s1.trans s2⟩
  by_cases hcb1 : c = b + 1
  · subst c
    have s1 := ReachesE.of_step_eq (R_even_TL_b1 hh b (by omega) hch)
    rcases even_BR_to_Lambda hh (2 * h - b) (2 * h - 1 - b) (by omega) (by omega) (by omega) (by omega) with ⟨c', hc', s2⟩
    exact ⟨c', hc', s1.trans s2⟩
  · have s1 := ReachesE.of_step_eq (R_even_TL_gt2 hh b c (by omega) (by omega) hch)
    rcases even_BR_to_Lambda hh (2 * h + 1 - b) (2 * h + 1 - c) (by omega) (by omega) (by omega) (by omega) with ⟨c', hc', s2⟩
    exact ⟨c', hc', s1.trans s2⟩

theorem even_TR_low_to_Lambda {h : ℕ} (hh : 3 ≤ h) (b c : ℕ)
    (hb0 : 1 ≤ b) (hbh : b < h) (hc0 : h ≤ c) (hcl : c < h + b) :
    ∃ c' < 2 * h, ReachesE h (b, c) (0, c') := by
  have s1 := even_TR_climb hh (h - 1 - b) b c hb0 (by omega) hc0 (by omega)
  rw [show b + (h - 1 - b) = h - 1 by omega] at s1
  have s2 := ReachesE.of_step_eq (R_even_TR_bot hh (c + (h - 1 - b)) (by omega) (by omega))
  rcases even_BR_to_Lambda hh h (c + (h - 1 - b)) le_rfl (by omega) (by omega) (by omega) with ⟨c', hc', s3⟩
  exact ⟨c', hc', (s1.trans s2).trans s3⟩

theorem even_c0_low_to_Lambda {h : ℕ} (hh : 3 ≤ h) (b : ℕ) (hb0 : 1 ≤ b) (hbh : b < h) :
    ∃ c' < 2 * h, ReachesE h (b, 0) (0, c') := by
  have s1 := ReachesE.of_step_eq (R_even_c0 (h := h) b hb0 (by omega))
  by_cases hbm : b + 1 < h
  · rcases even_TL_to_Lambda hh 1 (b + 1) le_rfl (by omega) (by omega) hbm with ⟨c', hc', s2⟩
    exact ⟨c', hc', s1.trans s2⟩
  · have hbe : b + 1 = h := by omega
    rw [hbe] at s1
    rcases even_TR_low_to_Lambda hh 1 h le_rfl (by omega) le_rfl (by omega) with ⟨c', hc', s2⟩
    exact ⟨c', hc', s1.trans s2⟩

theorem even_TR_to_Lambda {h : ℕ} (hh : 3 ≤ h) (b c : ℕ)
    (hb0 : 1 ≤ b) (hbh : b < h) (hc0 : h ≤ c) (hcm : c < 2 * h) :
    ∃ c' < 2 * h, ReachesE h (b, c) (0, c') := by
  by_cases hcl : c < h + b
  · exact even_TR_low_to_Lambda hh b c hb0 hbh hc0 hcl
  · have s1 := even_TR_climb hh (2 * h - 1 - c) b c hb0 (by omega) hc0 (by omega)
    rw [show c + (2 * h - 1 - c) = 2 * h - 1 by omega] at s1
    have s2 := ReachesE.of_step_eq (R_even_cm1_L (b + (2 * h - 1 - c)) (by omega) (by omega) hh)
    rcases even_c0_low_to_Lambda hh (b + (2 * h - 1 - c)) (by omega) (by omega) with ⟨c', hc', s3⟩
    exact ⟨c', hc', (s1.trans s2).trans s3⟩

theorem even_c0_to_Lambda {h : ℕ} (hh : 3 ≤ h) (b : ℕ) (hb0 : 1 ≤ b) (hbm : b < 2 * h) :
    ∃ c' < 2 * h, ReachesE h (b, 0) (0, c') := by
  by_cases hbh : b < h
  · exact even_c0_low_to_Lambda hh b hb0 hbh
  by_cases hbt : b = 2 * h - 1
  · subst b
    exact ⟨0, by omega, ReachesE.of_step_eq (R_even_c0_top hh)⟩
  · have s1 := ReachesE.of_step_eq (R_even_c0 (h := h) b hb0 (by omega))
    rcases even_TR_to_Lambda hh 1 (b + 1) le_rfl (by omega) (by omega) (by omega) with ⟨c', hc', s2⟩
    exact ⟨c', hc', s1.trans s2⟩

theorem even_BL_lt_to_Lambda {h : ℕ} (hh : 3 ≤ h) (b c : ℕ)
    (hb0 : h ≤ b) (hc0 : 1 ≤ c) (hsum : b + c < 2 * h - 1) :
    ∃ c' < 2 * h, ReachesE h (b, c) (0, c') := by
  have s1 := ReachesE.of_step_eq (R_even_BL_lt hh b c hb0 hc0 hsum)
  by_cases hbh : b = h
  · subst b
    rw [show 2 * h - h = h by omega] at s1
    rcases even_TR_to_Lambda hh (c + 1) h (by omega) (by omega) le_rfl (by omega) with ⟨c', hc', s2⟩
    exact ⟨c', hc', s1.trans s2⟩
  · rcases even_TL_to_Lambda hh (c + 1) (2 * h - b) (by omega) (by omega) (by omega) (by omega) with ⟨c', hc', s2⟩
    exact ⟨c', hc', s1.trans s2⟩

theorem even_BL_gt_to_Lambda {h : ℕ} (hh : 3 ≤ h) (b c : ℕ)
    (hb0 : h < b) (hbm : b < 2 * h) (hc0 : 1 ≤ c) (hch : c < h) (hsum : 2 * h - 1 < b + c) :
    ∃ c' < 2 * h, ReachesE h (b, c) (0, c') := by
  by_cases hcm1 : c = h - 1
  · subst c
    have s1 := ReachesE.of_step_eq (R_even_BL_gt_hm1 hh b hb0 hbm)
    by_cases hb1 : b = h + 1
    · subst b
      rw [show 2 * h - (h + 1) = h - 1 by omega] at s1
      have s2 := ReachesE.of_step_eq (R_even_BL_h_hm1 hh)
      rcases even_BR_to_Lambda hh (h + 1) (h + 1) (by omega) (by omega) (by omega) (by omega) with ⟨c', hc', s3⟩
      exact ⟨c', hc', (s1.trans s2).trans s3⟩
    · rcases even_BL_lt_to_Lambda hh h (2 * h - b) le_rfl (by omega) (by omega) with ⟨c', hc', s2⟩
      exact ⟨c', hc', s1.trans s2⟩
  · have s1 := ReachesE.of_step_eq (R_even_BL_gt hh b c hb0 hbm hc0 (by omega) hsum)
    rcases even_TL_to_Lambda hh (c + 1) (2 * h + 1 - b) (by omega) (by omega) (by omega) (by omega) with ⟨c', hc', s2⟩
    exact ⟨c', hc', s1.trans s2⟩

theorem even_all_to_Lambda {h : ℕ} (hh : 3 ≤ h) (b c : ℕ) (hb : b < 2 * h) (hc : c < 2 * h) :
    ∃ c' < 2 * h, ReachesE h (b, c) (0, c') := by
  by_cases hb0 : b = 0
  · subst b; exact ⟨c, hc, ReachesE.refl _⟩
  by_cases hc0 : c = 0
  · subst c; exact even_c0_to_Lambda hh b (by omega) hb
  by_cases hbh : b < h
  · by_cases hch : c < h
    · exact even_TL_to_Lambda hh b c (by omega) hbh (by omega) hch
    · exact even_TR_to_Lambda hh b c (by omega) hbh (by omega) hc
  · by_cases hch : c < h
    · by_cases hhh : b = h ∧ c = h - 1
      · rcases hhh with ⟨hbe, hce⟩
        subst b; subst c
        have s1 := ReachesE.of_step_eq (R_even_BL_h_hm1 hh)
        rcases even_BR_to_Lambda hh (h + 1) (h + 1) (by omega) (by omega) (by omega) (by omega) with ⟨c', hc', s2⟩
        exact ⟨c', hc', s1.trans s2⟩
      by_cases hsum : b + c = 2 * h - 1
      · have s1 := ReachesE.of_step_eq (R_even_BL_diag hh b c (by omega) hb (by omega) hsum)
        rcases even_BL_gt_to_Lambda hh (b + 1) c (by omega) (by omega) (by omega) hch (by omega) with ⟨c', hc', s2⟩
        exact ⟨c', hc', s1.trans s2⟩
      by_cases hslt : b + c < 2 * h - 1
      · exact even_BL_lt_to_Lambda hh b c (by omega) (by omega) hslt
      · exact even_BL_gt_to_Lambda hh b c (by omega) hb (by omega) hch (by omega)
    · exact even_BR_to_Lambda hh b c (by omega) hb (by omega) hc

/-! #### 1D Cycle on `Λ = {(0, c)}` for `m = 2 * h` (`h ≥ 3`) -/

theorem even_0_step2 {h c : ℕ} (hh : 3 ≤ h) (hc0 : 2 ≤ c) (hc1 : c ≤ 2 * h - 3) :
    ReachesE h (0, c) (0, c + 2) := by
  by_cases hch : c < h
  · have s1 := ReachesE.of_step_eq (R_even_b0_L c (by omega) hch)
    have s2 := ReachesE.of_step_eq (R_even_TL_c1 hh c hc0 hch)
    have s3 := ReachesE.of_step_eq (R_even_cm1_H (2 * h - 1 - c) (by omega) hh)
    rw [show 2 * h + 1 - (2 * h - 1 - c) = c + 2 by omega] at s3
    exact (s1.trans s2).trans s3
  by_cases hce : c = h
  · subst c
    have s1 := ReachesE.of_step_eq (R_even_b0_H h le_rfl hh)
    have s2 := ReachesE.of_step_eq (R_even_c0 (h := h) h (by omega) (by omega))
    have s3 := even_TR_climb hh (h - 2) 1 (h + 1) le_rfl (by omega) (by omega) (by omega)
    rw [show 1 + (h - 2) = h - 1 by omega, show h + 1 + (h - 2) = 2 * h - 1 by omega] at s3
    have s4 := ReachesE.of_step_eq (R_even_cm1_L (h - 1) (by omega) (by omega) hh)
    have s5 := ReachesE.of_step_eq (R_even_c0 (h := h) (h - 1) (by omega) (by omega))
    rw [show h - 1 + 1 = h by omega] at s5
    have s6 := even_TR_climb hh (h - 2) 1 h le_rfl (by omega) le_rfl (by omega)
    rw [show 1 + (h - 2) = h - 1 by omega, show h + (h - 2) = 2 * h - 2 by omega] at s6
    have s7 := ReachesE.of_step_eq (R_even_TR_bot hh (2 * h - 2) (by omega) (by omega))
    have s8 := ReachesE.of_step_eq (R_even_BR_hm2 hh)
    exact ((((((s1.trans s2).trans s3).trans s4).trans s5).trans s6).trans s7).trans s8
  · -- h + 1 <= c <= 2 * h - 3
    have s1 := ReachesE.of_step_eq (R_even_b0_H c (by omega) hh)
    have s2 := ReachesE.of_step_eq (R_even_c0 (h := h) c (by omega) (by omega))
    have s3 := even_TR_climb hh (2 * h - 2 - c) 1 (c + 1) le_rfl (by omega) (by omega) (by omega)
    rw [show 1 + (2 * h - 2 - c) = 2 * h - 1 - c by omega,
      show c + 1 + (2 * h - 2 - c) = 2 * h - 1 by omega] at s3
    have s4 := ReachesE.of_step_eq (R_even_cm1_L (2 * h - 1 - c) (by omega) (by omega) hh)
    have s5 := ReachesE.of_step_eq (R_even_c0 (h := h) (2 * h - 1 - c) (by omega) (by omega))
    rw [show 2 * h - 1 - c + 1 = 2 * h - c by omega] at s5
    have s6 := ReachesE.of_step_eq (R_even_TL_1ge3 hh (2 * h - c) (by omega) (by omega))
    rw [show 2 * h + 2 - (2 * h - c) = c + 2 by omega] at s6
    exact ((((s1.trans s2).trans s3).trans s4).trans s5).trans s6

theorem even_0_climb2 {h : ℕ} (hh : 3 ≤ h) :
    ∀ k c : ℕ, 2 ≤ c → c + 2 * k < 2 * h → ReachesE h (0, c) (0, c + 2 * k) := by
  intro k
  induction k with
  | zero => intro c _ _; simpa using ReachesE.refl _
  | succ k ih =>
    intro c hc0 hck
    have s1 := even_0_step2 hh hc0 (by omega)
    have s2 := ih (c + 2) (by omega) (by omega)
    rw [show c + 2 + 2 * k = c + 2 * (k + 1) by omega] at s2
    exact s1.trans s2

theorem even_00_to_all_0c {h : ℕ} (hh : 3 ≤ h) (c : ℕ) (hc : c < 2 * h) :
    ReachesE h (0, 0) (0, c) := by
  have r01 : ReachesE h (0, 0) (0, 1) := ReachesE.of_step_eq R_even_b0_c0
  have r12 : ReachesE h (0, 1) (0, 2) := by
    have s1 := ReachesE.of_step_eq (R_even_b0_L (h := h) 1 le_rfl (by omega))
    have s2 := ReachesE.of_step_eq (R_even_TL_1le2 hh 1 le_rfl (by omega))
    have s3 := ReachesE.of_step_eq (R_even_cm1_H (2 * h - 1) (by omega) hh)
    rw [show 2 * h + 1 - (2 * h - 1) = 2 by omega] at s3
    exact (s1.trans s2).trans s3
  have r02 : ReachesE h (0, 0) (0, 2) := r01.trans r12
  by_cases hc0 : c = 0
  · subst c; exact ReachesE.refl _
  by_cases hc1 : c = 1
  · subst c; exact r01
  by_cases hpar : c % 2 = 0
  · have s := even_0_climb2 hh ((c - 2) / 2) 2 le_rfl (by omega)
    rw [show 2 + 2 * ((c - 2) / 2) = c by omega] at s
    exact r02.trans s
  · have r2_m2 : ReachesE h (0, 2) (0, 2 * h - 2) := by
      have s := even_0_climb2 hh (h - 2) 2 le_rfl (by omega)
      rwa [show 2 + 2 * (h - 2) = 2 * h - 2 by omega] at s
    have rm2_3 : ReachesE h (0, 2 * h - 2) (0, 3) := by
      have s1 := ReachesE.of_step_eq (R_even_b0_H (2 * h - 2) (by omega) hh)
      have s2 := ReachesE.of_step_eq (R_even_c0 (h := h) (2 * h - 2) (by omega) (by omega))
      rw [show 2 * h - 2 + 1 = 2 * h - 1 by omega] at s2
      have s3 := ReachesE.of_step_eq (R_even_cm1_L 1 le_rfl (by omega) hh)
      have s4 := ReachesE.of_step_eq (R_even_c0 (h := h) 1 le_rfl (by omega))
      have s5 := ReachesE.of_step_eq (R_even_TL_1le2 hh 2 (by omega) le_rfl)
      have s6 := even_D1_to_hh hh (h - 3) (by omega)
      rw [show h + 2 + (h - 3) = 2 * h - 1 by omega,
        show h + 1 + (h - 3) = 2 * h - 2 by omega] at s6
      have s7 := (even_hh_to_hp1 hh).trans (even_D0_to_03 hh _ (h + 1) le_rfl (by omega) rfl)
      exact (((((s1.trans s2).trans s3).trans s4).trans s5).trans s6).trans s7
    have s := even_0_climb2 hh ((c - 3) / 2) 3 (by omega) (by omega)
    rw [show 3 + 2 * ((c - 3) / 2) = c by omega] at s
    exact ((r02.trans r2_m2).trans rm2_3).trans s

theorem main_even {h : ℕ} (hh : 3 ≤ h) (x : State (2 * h)) :
    Reaches (2 * h) (0, 0, 0) x := by
  refine reaches_all_of_sections (m := 2 * h) (by omega) (reaches_a0 (by omega)) ?_ ?_ x
  · intro b c hb hc
    rcases even_all_to_Lambda hh b c hb hc with ⟨c', hc', hr⟩
    exact ⟨c', hc', reaches_of_reachesE hh hb hc hr⟩
  · intro c hc
    exact reaches_of_reachesE hh (by omega) (by omega) (even_00_to_all_0c hh c hc)

/-! ### Section 4: Exact 2D Return Map `R_odd` for `m = 2 * h + 1` (`h ≥ 4`) -/

def R_odd (h : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  let b := p.1
  let c := p.2
  let m := 2 * h + 1
  if b = 0 then
    if c = 0 then (0, 1)
    else if c ≤ h then (c, 1)
    else (c, 0)
  else if c = 0 then
    if b = m - 1 then (0, 0) else (1, b + 1)
  else if c = m - 1 then
    if b < h then (b, 0)
    else if b = h then (h + 1, m - 2)
    else if b = h + 1 then (h, 0)
    else (0, m + 1 - b)
  else if b < h ∧ h ≤ c then
    (b + 1, c + 1)
  else if b < h ∧ c < h then
    if b = 1 then
      if c ≤ 2 then (m - 1, m - c) else (0, m + 2 - c)
    else
      if c ≤ b + 1 then (m - b, m - c) else (m + 1 - b, m + 1 - c)
  else if h ≤ b ∧ c < h then
    if b = h then (h + 1, m - 2 - c)
    else if b + c = m - 1 then (b + 1, c)
    else if b + c < m - 1 then (c + 1, m - b)
    else (c + 1, m + 1 - b)
  else
    if b = h then
      if c = h then (h + 2, h + 1)
      else if c = m - 3 then (0, h + 3)
      else if c = m - 2 then (h + 1, m - 1)
      else (c + 3, h + 2)
    else if b = h + 1 then
      if c = h then (h + 1, h - 1)
      else if c = m - 2 then (0, h + 2)
      else (c + 2, h + 1)
    else
      if c = h then
        if b = m - 1 then (0, h + 1) else (h + 1, m - 1 - b)
      else if c + 1 < b then (c + 1, m - b)
      else (c + 1, m + 1 - b)

theorem R_odd_lt {h : ℕ} (hh : 4 ≤ h) {p : ℕ × ℕ} (hb : p.1 < 2 * h + 1) (hc : p.2 < 2 * h + 1) :
    (R_odd h p).1 < 2 * h + 1 ∧ (R_odd h p).2 < 2 * h + 1 := by
  rcases p with ⟨b, c⟩
  dsimp at hb hc
  unfold R_odd
  dsimp
  by_cases h1 : b = 0
  · simp only [h1, ↓reduceIte]; split_ifs <;> exact ⟨by omega, by omega⟩
  simp only [h1, ↓reduceIte]
  by_cases h2 : c = 0
  · simp only [h2, ↓reduceIte]; split_ifs <;> exact ⟨by omega, by omega⟩
  simp only [h2, ↓reduceIte]
  by_cases h3 : c = 2 * h
  · simp only [h3, ↓reduceIte]; split_ifs <;> exact ⟨by omega, by omega⟩
  simp only [h3, ↓reduceIte]
  by_cases h4 : b < h ∧ h ≤ c
  · simp only [h4, and_self, ↓reduceIte]; exact ⟨by omega, by omega⟩
  simp only [h4, ↓reduceIte]
  by_cases h5 : b < h ∧ c < h
  · simp only [h5, and_self, ↓reduceIte]; split_ifs <;> exact ⟨by omega, by omega⟩
  simp only [h5, ↓reduceIte]
  by_cases h6 : h ≤ b ∧ c < h
  · simp only [h6, and_self, ↓reduceIte]; split_ifs <;> exact ⟨by omega, by omega⟩
  simp only [h6, ↓reduceIte]
  split_ifs <;> exact ⟨by omega, by omega⟩

theorem marked_odd_iff {h b c : ℕ} (hh : 1 ≤ h) :
    marked (2 * h + 1) b c ↔
      (b = 2 * h ∧ c = h) ∨
      (b < h ∧ h ≤ c ∧ c < 2 * h + 1 ∧ ¬ (b = 0 ∧ c = h)) ∨
      (h < b ∧ b < 2 * h + 1 ∧ c = 2 * h - b) := by
  unfold marked
  have hmod : (2 * h + 1) % 2 = 1 := by omega
  have hdiv : (2 * h + 1) / 2 = h := by omega
  have hsub : 2 * h + 1 - 1 = 2 * h := by omega
  simp only [hmod, hdiv, hsub, true_and]
  by_cases h1 : b = 0 ∧ c = h
  · rcases h1 with ⟨hb0, hch⟩
    subst b; subst c
    simp only [and_self, ↓reduceIte, not_true_eq_false, and_false, false_iff]
    rintro (⟨h0, _⟩ | h0 | ⟨h0, _, _⟩)
    · omega
    · exact h0
    · omega
  simp only [h1, ↓reduceIte, not_false_eq_true, and_true]
  by_cases h2 : b = 2 * h ∧ c = h
  · simp only [h2, and_self, ↓reduceIte, true_or]
  simp only [h2, ↓reduceIte, false_or]

theorem step_mkState_unmarked_wrap_odd (h : ℕ) {b c : ℕ} (hb : b < 2 * h + 1) (hc : c < 2 * h + 1)
    (hmk : ¬ marked (2 * h + 1) b c) :
    step (2 * h + 1) (mkState (2 * h + 1) (2 * h) b c) = mkState (2 * h + 1) b c 0 := by
  have hs := step_mkState_unmarked_wrap (m := 2 * h + 1) (by omega) hb hc hmk
  rwa [show 2 * h + 1 - 1 = 2 * h by omega] at hs

theorem exit_odd_b_top_ch {h a : ℕ} (hh : 4 ≤ h) (_ha0 : 1 ≤ a) (ham : a < 2 * h) :
    Reaches (2 * h + 1) (mkState (2 * h + 1) a (2 * h) h) (mkState (2 * h + 1) 0 (h + 1) a) := by
  have hm1 : marked (2 * h + 1) (2 * h) h := by
    rw [marked_odd_iff (by omega)]; exact Or.inl ⟨rfl, rfl⟩
  have hm2 : ¬ marked (2 * h + 1) h a := by rw [marked_odd_iff (by omega)]; omega
  have hm3 : ¬ marked (2 * h + 1) a 0 := by rw [marked_odd_iff (by omega)]; omega
  have hm4 : marked (2 * h + 1) 0 (h + 1) := by
    rw [marked_odd_iff (by omega)]; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)
  have s1 := step_mkState_marked (b := 2 * h) (c := h) a (by omega) (by omega) hm1
  have s2 := step_mkState_unmarked_wrap_odd h (b := h) (c := a) (by omega) (by omega) hm2
  have s3 := step_mkState_unmarked (b := a) (c := 0) h (by omega) (by omega) hm3
  have s4 := step_mkState_marked (b := 0) (c := h + 1) a (by omega) (by omega) hm4
  exact ⟨4, by simp [Function.iterate_succ_apply, s1, s2, s3, s4]⟩

theorem reaches_R_odd_TL {h : ℕ} (hh : 4 ≤ h) (b c : ℕ)
    (hb0 : 1 ≤ b) (hbh : b < h) (hc0 : 1 ≤ c) (hch : c < h) :
    Reaches (2 * h + 1) (mkState (2 * h + 1) 0 b c)
      (mkState (2 * h + 1) 0 (R_odd h (b, c)).1 (R_odd h (b, c)).2) := by
  have hm : 6 ≤ 2 * h + 1 := by omega
  have hm1 : 1 ≤ h := by omega
  unfold R_odd; dsimp
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos ⟨hbh, hch⟩]
  by_cases hb1 : b = 1
  · subst b; simp only [↓reduceIte]
    by_cases hc1 : c = 1
    · subst c; simp only [show (1 : ℕ) ≤ 2 by omega, ↓reduceIte]
      have r1 := reaches_to (phase_LLL (m := 2 * h + 1) (a := 0) (b := 1) (c := 1)
        (k := h - 2) hm (by omega) (by omega) (by omega))
        (h - 2) (h - 1) (h - 1) (by omega) (by omega) (by omega)
      have r2 := step3_reaches (m := 2 * h + 1) (h - 2) (h - 1) (h - 1) (h - 1) h (h - 1)
        (by omega) (by omega) (by omega) (by omega)
        (Or.inr ⟨by rw [marked_odd_iff hm1]; omega, by omega⟩)
        (Or.inr ⟨by rw [marked_odd_iff hm1]; omega, by omega⟩)
        (Or.inl ⟨by rw [marked_odd_iff hm1]; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩), rfl⟩)
      have r3 := step3_reaches (m := 2 * h + 1) (h - 1) h (h - 1) h h h
        (by omega) (by omega) (by omega) (by omega)
        (Or.inr ⟨by rw [marked_odd_iff hm1]; omega, by omega⟩)
        (Or.inl ⟨by rw [marked_odd_iff hm1]; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩), rfl⟩)
        (Or.inr ⟨by rw [marked_odd_iff hm1]; omega, by omega⟩)
      have r4 := reaches_to (phase_HHH (m := 2 * h + 1) (a := h) (b := h) (c := h)
        (k := h) hm (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (2 * h) (2 * h) (2 * h) (by omega) (by omega) (by omega)
      have s1 := step_mkState_unmarked_wrap_odd h (b := 2 * h) (c := 2 * h) (by omega) (by omega)
        (by rw [marked_odd_iff hm1]; omega)
      have s2 := step_mkState_marked (m := 2 * h + 1) (b := 2 * h) (c := 0) (2 * h) (by omega) (by omega)
        (by rw [marked_odd_iff hm1]; exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))
      have s3 := step_mkState_marked (m := 2 * h + 1) (b := 0) (c := 2 * h) (2 * h) (by omega) (by omega)
        (by rw [marked_odd_iff hm1]; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩))
      have r5 : Reaches (2 * h + 1) (mkState (2 * h + 1) (2 * h) (2 * h) (2 * h))
          (mkState (2 * h + 1) 0 (2 * h) (2 * h)) :=
        ⟨3, by simp [Function.iterate_succ_apply, s1, s2, s3]⟩
      exact reaches_to ((((r1.trans r2).trans r3).trans r4).trans r5) 0 (2 * h) (2 * h) rfl rfl rfl
    by_cases hc2 : c = 2
    · subst c; simp only [show (2 : ℕ) ≤ 2 by omega, ↓reduceIte]
      have r1 := reaches_to (phase_LLL (m := 2 * h + 1) (a := 0) (b := 1) (c := 2)
        (k := h - 2) hm (by omega) (by omega) (by omega))
        (h - 2) (h - 1) h (by omega) (by omega) (by omega)
      have r2 := step3_reaches (m := 2 * h + 1) (h - 2) (h - 1) h (h - 2) h h
        (by omega) (by omega) (by omega) (by omega)
        (Or.inl ⟨by rw [marked_odd_iff hm1]; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩), rfl⟩)
        (Or.inr ⟨by rw [marked_odd_iff hm1]; omega, by omega⟩)
        (Or.inl ⟨by rw [marked_odd_iff hm1]; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩), rfl⟩)
      have r3 := step3_reaches (m := 2 * h + 1) (h - 2) h h (h - 1) (h + 1) h
        (by omega) (by omega) (by omega) (by omega)
        (Or.inr ⟨by rw [marked_odd_iff hm1]; omega, by omega⟩)
        (Or.inr ⟨by rw [marked_odd_iff hm1]; omega, by omega⟩)
        (Or.inl ⟨by rw [marked_odd_iff hm1]; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩), rfl⟩)
      have r4 := reaches_to (phase_HHH (m := 2 * h + 1) (a := h - 1) (b := h + 1) (c := h)
        (k := h - 1) hm (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (2 * h - 2) (2 * h) (2 * h - 1) (by omega) (by omega) (by omega)
      have r5 := exit_from_b_top (m := 2 * h + 1) (2 * h - 2) (2 * h - 1) hm (by omega) (by omega)
        (by rw [marked_odd_iff hm1]; omega) (by rw [marked_odd_iff hm1]; omega)
        (by rw [marked_odd_iff hm1]; omega)
      have hm0 : marked (2 * h + 1) 0 (2 * h - 1 + 1) := by
        rw [marked_odd_iff hm1]; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)
      simp only [hm0, ↓reduceIte] at r5
      exact reaches_to ((((r1.trans r2).trans r3).trans r4).trans r5)
        0 (2 * h) (2 * h - 1) rfl (by omega) (by omega)
    · simp only [show ¬ c ≤ 2 by omega, ↓reduceIte]
      have r1 := reaches_to (phase_LLL (m := 2 * h + 1) (a := 0) (b := 1) (c := c)
        (k := h - c) hm (by omega) (by omega) (by omega))
        (h - c) (h - c + 1) h (by omega) (by omega) (by omega)
      have r2 := reaches_to (phase_LLH (m := 2 * h + 1) (a := h - c) (b := h - c + 1) (c := h)
        (k := c - 2) hm (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun t ht => by omega))
        (h - c) (h - 1) (h + c - 2) rfl (by omega) (by omega)
      have r3 := step3_reaches (m := 2 * h + 1) (h - c) (h - 1) (h + c - 2) (h - c) h (h + c - 2)
        (by omega) (by omega) (by omega) (by omega)
        (Or.inl ⟨by rw [marked_odd_iff hm1]; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩), rfl⟩)
        (Or.inr ⟨by rw [marked_odd_iff hm1]; omega, by omega⟩)
        (Or.inl ⟨by rw [marked_odd_iff hm1]; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩), rfl⟩)
      have r4 := reaches_to (phase_LHH_nodig (m := 2 * h + 1) (a := h - c) (b := h) (c := h + c - 2)
        (k := 1) hm (by omega) (by omega) (by omega) (by omega) (by omega) (fun t ht => by omega))
        (h - c + 1) (h + 1) (h + c - 2) (by omega) (by omega) rfl
      have r5 := step3_reaches (m := 2 * h + 1) (h - c + 1) (h + 1) (h + c - 2)
        (h - c + 2) (h + 1) (h + c - 2) (by omega) (by omega) (by omega) (by omega)
        (Or.inr ⟨by rw [marked_odd_iff hm1]; omega, by omega⟩)
        (Or.inl ⟨by rw [marked_odd_iff hm1]; exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩), rfl⟩)
        (Or.inl ⟨by rw [marked_odd_iff hm1]; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩), rfl⟩)
      have r6 := reaches_to (phase_LHH_nodig (m := 2 * h + 1) (a := h - c + 2) (b := h + 1)
        (c := h + c - 2) (k := c - 3) hm (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun t ht => by omega))
        (h - 1) (h + c - 2) (h + c - 2) (by omega) (by omega) rfl
      have r7 := reaches_to (phase_HHH (m := 2 * h + 1) (a := h - 1) (b := h + c - 2) (c := h + c - 2)
        (k := h + 2 - c) hm (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (2 * h + 1 - c) (2 * h) (2 * h) (by omega) (by omega) (by omega)
      have r8 := exit_from_b_top_c_top (m := 2 * h + 1) (2 * h + 1 - c) hm (by omega)
        (by rw [marked_odd_iff hm1]; omega)
      exact reaches_to (((((((r1.trans r2).trans r3).trans r4).trans r5).trans r6).trans r7).trans r8)
        0 0 (2 * h + 1 + 2 - c) rfl rfl (by omega)
  simp only [hb1, ↓reduceIte]
  by_cases hc1 : c = 1
  · subst c; simp only [show (1 : ℕ) ≤ b + 1 by omega, ↓reduceIte]
    have r1 := reaches_to (phase_LLL (m := 2 * h + 1) (a := 0) (b := b) (c := 1)
      (k := h - b - 1) hm (by omega) (by omega) (by omega))
      (h - b - 1) (h - 1) (h - b) (by omega) (by omega) (by omega)
    have r2 := step3_reaches (m := 2 * h + 1) (h - b - 1) (h - 1) (h - b) (h - b) h (h - b)
      (by omega) (by omega) (by omega) (by omega)
      (Or.inr ⟨by rw [marked_odd_iff hm1]; omega, by omega⟩)
      (Or.inr ⟨by rw [marked_odd_iff hm1]; omega, by omega⟩)
      (Or.inl ⟨by rw [marked_odd_iff hm1]; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩), rfl⟩)
    have r3 := reaches_to (phase_LHL_nodig (m := 2 * h + 1) (a := h - b) (b := h) (c := h - b)
      (k := b - 1) hm (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun t ht => by omega))
      (h - 1) (h + b - 1) (h - b) (by omega) (by omega) rfl
    have r4 := step3_reaches (m := 2 * h + 1) (h - 1) (h + b - 1) (h - b) h (h + b - 1) (h - b + 1)
      (by omega) (by omega) (by omega) (by omega)
      (Or.inr ⟨by rw [marked_odd_iff hm1]; omega, by omega⟩)
      (Or.inl ⟨by rw [marked_odd_iff hm1]; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩), rfl⟩)
      (Or.inr ⟨by rw [marked_odd_iff hm1]; omega, by omega⟩)
    have r5 := step3_reaches (m := 2 * h + 1) h (h + b - 1) (h - b + 1) h (h + b - 1) (h - b + 2)
      (by omega) (by omega) (by omega) (by omega)
      (Or.inl ⟨by rw [marked_odd_iff hm1]; exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩), rfl⟩)
      (Or.inl ⟨by rw [marked_odd_iff hm1]; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩), rfl⟩)
      (Or.inr ⟨by rw [marked_odd_iff hm1]; omega, by omega⟩)
    have r6 := reaches_to (phase_HHL_nodig (m := 2 * h + 1) (a := h) (b := h + b - 1)
      (c := h - b + 2) (k := b - 2) hm (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (fun t ht => by omega) (fun t ht => by omega))
      (h + b - 2) (h + b - 1) h (by omega) rfl (by omega)
    have r7 := reaches_to (phase_HHH (m := 2 * h + 1) (a := h + b - 2) (b := h + b - 1) (c := h)
      (k := h + 1 - b) hm (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (2 * h - 1) (2 * h) (2 * h + 1 - b) (by omega) (by omega) (by omega)
    have s1 := step_mkState_unmarked (m := 2 * h + 1) (b := 2 * h) (c := 2 * h + 1 - b)
      (2 * h - 1) (by omega) (by omega) (by rw [marked_odd_iff hm1]; omega)
    rw [show 2 * h - 1 + 1 = 2 * h by omega] at s1
    have s2 := step_mkState_unmarked_wrap_odd h (b := 2 * h + 1 - b) (c := 2 * h)
      (by omega) (by omega) (by rw [marked_odd_iff hm1]; omega)
    have s3 := step_mkState_marked (m := 2 * h + 1) (b := 2 * h) (c := 0)
      (2 * h + 1 - b) (by omega) (by omega)
      (by rw [marked_odd_iff hm1]; exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))
    have s4 := step_mkState_marked (m := 2 * h + 1) (b := 0) (c := 2 * h + 1 - b)
      (2 * h) (by omega) (by omega)
      (by rw [marked_odd_iff hm1]; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩))
    have r8 : Reaches (2 * h + 1) (mkState (2 * h + 1) (2 * h - 1) (2 * h) (2 * h + 1 - b))
        (mkState (2 * h + 1) 0 (2 * h + 1 - b) (2 * h)) :=
      ⟨4, by simp [Function.iterate_succ_apply, s1, s2, s3, s4]⟩
    exact reaches_to (((((((r1.trans r2).trans r3).trans r4).trans r5).trans r6).trans r7).trans r8)
      0 (2 * h + 1 - b) (2 * h) rfl rfl rfl
  by_cases hcb : c < b
  · simp only [show c ≤ b + 1 by omega, ↓reduceIte]
    have r1 := reaches_to (phase_LLL (m := 2 * h + 1) (a := 0) (b := b) (c := c)
      (k := h - b - 1) hm (by omega) (by omega) (by omega))
      (h - b - 1) (h - 1) (h - b + c - 1) (by omega) (by omega) (by omega)
    have r2 := step3_reaches (m := 2 * h + 1) (h - b - 1) (h - 1) (h - b + c - 1)
      (h - b) h (h - b + c - 1) (by omega) (by omega) (by omega) (by omega)
      (Or.inr ⟨by rw [marked_odd_iff hm1]; omega, by omega⟩)
      (Or.inr ⟨by rw [marked_odd_iff hm1]; omega, by omega⟩)
      (Or.inl ⟨by rw [marked_odd_iff hm1]; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩), rfl⟩)
    have r3 := reaches_to (phase_LHL_nodig (m := 2 * h + 1) (a := h - b) (b := h)
      (c := h - b + c - 1) (k := b - c + 1) hm (by omega) (by omega) (by omega) (by omega)
      (by omega) (fun t ht => by omega))
      (h - c + 1) (h + b - c + 1) (h - b + c - 1) (by omega) (by omega) rfl
    have r4 := step3_reaches (m := 2 * h + 1) (h - c + 1) (h + b - c + 1) (h - b + c - 1)
      (h - c + 1) (h + b - c + 2) (h - b + c - 1) (by omega) (by omega) (by omega) (by omega)
      (Or.inl ⟨by rw [marked_odd_iff hm1]; exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩), rfl⟩)
      (Or.inr ⟨by rw [marked_odd_iff hm1]; omega, by omega⟩)
      (Or.inl ⟨by rw [marked_odd_iff hm1]; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩), rfl⟩)
    have r5 := reaches_to (phase_LHL_nodig (m := 2 * h + 1) (a := h - c + 1)
      (b := h + b - c + 2) (c := h - b + c - 1) (k := c - 2) hm (by omega) (by omega)
      (by omega) (by omega) (by omega) (fun t ht => by omega))
      (h - 1) (h + b) (h - b + c - 1) (by omega) (by omega) rfl
    have r6 := step3_reaches (m := 2 * h + 1) (h - 1) (h + b) (h - b + c - 1)
      h (h + b) (h - b + c) (by omega) (by omega) (by omega) (by omega)
      (Or.inr ⟨by rw [marked_odd_iff hm1]; omega, by omega⟩)
      (Or.inl ⟨by rw [marked_odd_iff hm1]; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩), rfl⟩)
      (Or.inr ⟨by rw [marked_odd_iff hm1]; omega, by omega⟩)
    have r7 := reaches_to (phase_HHL_nodig (m := 2 * h + 1) (a := h) (b := h + b)
      (c := h - b + c) (k := b - c) hm (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (fun t ht => by omega) (fun t ht => by omega))
      (h + b - c) (h + b) h (by omega) rfl (by omega)
    have r8 := reaches_to (phase_HHH (m := 2 * h + 1) (a := h + b - c) (b := h + b) (c := h)
      (k := h - b) hm (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (2 * h - c) (2 * h) (2 * h - b) (by omega) (by omega) (by omega)
    have r9 := exit_from_b_top (m := 2 * h + 1) (2 * h - c) (2 * h - b) hm (by omega) (by omega)
      (by rw [marked_odd_iff hm1]; omega) (by rw [marked_odd_iff hm1]; omega)
      (by rw [marked_odd_iff hm1]; omega)
    have hm0 : marked (2 * h + 1) 0 (2 * h - b + 1) := by
      rw [marked_odd_iff hm1]; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)
    simp only [hm0, ↓reduceIte] at r9
    exact reaches_to ((((((((r1.trans r2).trans r3).trans r4).trans r5).trans r6).trans r7).trans r8).trans r9)
      0 (2 * h + 1 - b) (2 * h + 1 - c) rfl (by omega) (by omega)
  by_cases hce : c = b
  · subst c; simp only [show b ≤ b + 1 by omega, ↓reduceIte]
    have r1 := reaches_to (phase_LLL (m := 2 * h + 1) (a := 0) (b := b) (c := b)
      (k := h - b - 1) hm (by omega) (by omega) (by omega))
      (h - b - 1) (h - 1) (h - 1) (by omega) (by omega) (by omega)
    have r2 := step3_reaches (m := 2 * h + 1) (h - b - 1) (h - 1) (h - 1) (h - b) h (h - 1)
      (by omega) (by omega) (by omega) (by omega)
      (Or.inr ⟨by rw [marked_odd_iff hm1]; omega, by omega⟩)
      (Or.inr ⟨by rw [marked_odd_iff hm1]; omega, by omega⟩)
      (Or.inl ⟨by rw [marked_odd_iff hm1]; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩), rfl⟩)
    have r3 := reaches_to (phase_LHL_nodig (m := 2 * h + 1) (a := h - b) (b := h) (c := h - 1)
      (k := 1) hm (by omega) (by omega) (by omega) (by omega) (by omega) (fun t ht => by omega))
      (h - b + 1) (h + 1) (h - 1) (by omega) (by omega) rfl
    have r4 := step3_reaches (m := 2 * h + 1) (h - b + 1) (h + 1) (h - 1)
      (h - b + 1) (h + 2) (h - 1) (by omega) (by omega) (by omega) (by omega)
      (Or.inl ⟨by rw [marked_odd_iff hm1]; exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩), rfl⟩)
      (Or.inr ⟨by rw [marked_odd_iff hm1]; omega, by omega⟩)
      (Or.inl ⟨by rw [marked_odd_iff hm1]; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩), rfl⟩)
    have r5 := reaches_to (phase_LHL_nodig (m := 2 * h + 1) (a := h - b + 1) (b := h + 2)
      (c := h - 1) (k := b - 2) hm (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun t ht => by omega))
      (h - 1) (h + b) (h - 1) (by omega) (by omega) rfl
    have r6 := step3_reaches (m := 2 * h + 1) (h - 1) (h + b) (h - 1) h (h + b) h
      (by omega) (by omega) (by omega) (by omega)
      (Or.inr ⟨by rw [marked_odd_iff hm1]; omega, by omega⟩)
      (Or.inl ⟨by rw [marked_odd_iff hm1]; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩), rfl⟩)
      (Or.inr ⟨by rw [marked_odd_iff hm1]; omega, by omega⟩)
    have r7 := reaches_to (phase_HHH (m := 2 * h + 1) (a := h) (b := h + b) (c := h)
      (k := h - b) hm (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (2 * h - b) (2 * h) (2 * h - b) (by omega) (by omega) (by omega)
    have r8 := exit_from_b_top (m := 2 * h + 1) (2 * h - b) (2 * h - b) hm (by omega) (by omega)
      (by rw [marked_odd_iff hm1]; omega) (by rw [marked_odd_iff hm1]; omega)
      (by rw [marked_odd_iff hm1]; omega)
    have hm0 : marked (2 * h + 1) 0 (2 * h - b + 1) := by
      rw [marked_odd_iff hm1]; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)
    simp only [hm0, ↓reduceIte] at r8
    exact reaches_to (((((((r1.trans r2).trans r3).trans r4).trans r5).trans r6).trans r7).trans r8)
      0 (2 * h + 1 - b) (2 * h + 1 - b) rfl (by omega) (by omega)
  by_cases hcb1 : c = b + 1
  · subst c; simp only [show b + 1 ≤ b + 1 by omega, ↓reduceIte]
    have r1 := reaches_to (phase_LLL (m := 2 * h + 1) (a := 0) (b := b) (c := b + 1)
      (k := h - b - 1) hm (by omega) (by omega) (by omega))
      (h - b - 1) (h - 1) h (by omega) (by omega) (by omega)
    have r2 := step3_reaches (m := 2 * h + 1) (h - b - 1) (h - 1) h (h - b - 1) h h
      (by omega) (by omega) (by omega) (by omega)
      (Or.inl ⟨by rw [marked_odd_iff hm1]; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩), rfl⟩)
      (Or.inr ⟨by rw [marked_odd_iff hm1]; omega, by omega⟩)
      (Or.inl ⟨by rw [marked_odd_iff hm1]; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩), rfl⟩)
    have r3 := reaches_to (phase_LHH_nodig (m := 2 * h + 1) (a := h - b - 1) (b := h) (c := h)
      (k := b) hm (by omega) (by omega) (by omega) (by omega) (by omega) (fun t ht => by omega))
      (h - 1) (h + b) h (by omega) (by omega) rfl
    have r4 := reaches_to (phase_HHH (m := 2 * h + 1) (a := h - 1) (b := h + b) (c := h)
      (k := h - b) hm (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (2 * h - 1 - b) (2 * h) (2 * h - b) (by omega) (by omega) (by omega)
    have r5 := exit_from_b_top (m := 2 * h + 1) (2 * h - 1 - b) (2 * h - b) hm (by omega) (by omega)
      (by rw [marked_odd_iff hm1]; omega) (by rw [marked_odd_iff hm1]; omega)
      (by rw [marked_odd_iff hm1]; omega)
    have hm0 : marked (2 * h + 1) 0 (2 * h - b + 1) := by
      rw [marked_odd_iff hm1]; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)
    simp only [hm0, ↓reduceIte] at r5
    exact reaches_to ((((r1.trans r2).trans r3).trans r4).trans r5)
      0 (2 * h + 1 - b) (2 * h + 1 - (b + 1)) rfl (by omega) (by omega)
  · simp only [show ¬ c ≤ b + 1 by omega, ↓reduceIte]
    have r1 := reaches_to (phase_LLL (m := 2 * h + 1) (a := 0) (b := b) (c := c)
      (k := h - c) hm (by omega) (by omega) (by omega))
      (h - c) (h - c + b) h (by omega) (by omega) (by omega)
    have r2 := reaches_to (phase_LLH (m := 2 * h + 1) (a := h - c) (b := h - c + b) (c := h)
      (k := c - b - 1) hm (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun t ht => by omega))
      (h - c) (h - 1) (h + c - b - 1) rfl (by omega) (by omega)
    have r3 := step3_reaches (m := 2 * h + 1) (h - c) (h - 1) (h + c - b - 1)
      (h - c) h (h + c - b - 1) (by omega) (by omega) (by omega) (by omega)
      (Or.inl ⟨by rw [marked_odd_iff hm1]; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩), rfl⟩)
      (Or.inr ⟨by rw [marked_odd_iff hm1]; omega, by omega⟩)
      (Or.inl ⟨by rw [marked_odd_iff hm1]; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩), rfl⟩)
    have r4 := reaches_to (phase_LHH_nodig (m := 2 * h + 1) (a := h - c) (b := h)
      (c := h + c - b - 1) (k := b) hm (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun t ht => by omega))
      (h - c + b) (h + b) (h + c - b - 1) (by omega) (by omega) rfl
    have r5 := step3_reaches (m := 2 * h + 1) (h - c + b) (h + b) (h + c - b - 1)
      (h - c + b + 1) (h + b) (h + c - b - 1) (by omega) (by omega) (by omega) (by omega)
      (Or.inr ⟨by rw [marked_odd_iff hm1]; omega, by omega⟩)
      (Or.inl ⟨by rw [marked_odd_iff hm1]; exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩), rfl⟩)
      (Or.inl ⟨by rw [marked_odd_iff hm1]; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩), rfl⟩)
    have r6 := reaches_to (phase_LHH_nodig (m := 2 * h + 1) (a := h - c + b + 1) (b := h + b)
      (c := h + c - b - 1) (k := c - b - 2) hm (by omega) (by omega) (by omega) (by omega)
      (by omega) (fun t ht => by omega))
      (h - 1) (h + c - 2) (h + c - b - 1) (by omega) (by omega) rfl
    have r7 := reaches_to (phase_HHH (m := 2 * h + 1) (a := h - 1) (b := h + c - 2)
      (c := h + c - b - 1) (k := h + 2 - c) hm (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega))
      (2 * h + 1 - c) (2 * h) (2 * h + 1 - b) (by omega) (by omega) (by omega)
    have r8 := exit_from_b_top (m := 2 * h + 1) (2 * h + 1 - c) (2 * h + 1 - b) hm (by omega)
      (by omega) (by rw [marked_odd_iff hm1]; omega) (by rw [marked_odd_iff hm1]; omega)
      (by rw [marked_odd_iff hm1]; omega)
    have hm0 : marked (2 * h + 1) 0 (2 * h + 1 - b + 1) := by
      rw [marked_odd_iff hm1]; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)
    simp only [hm0, ↓reduceIte] at r8
    exact reaches_to (((((((r1.trans r2).trans r3).trans r4).trans r5).trans r6).trans r7).trans r8)
      0 (2 * h + 1 + 1 - b) (2 * h + 1 + 1 - c) rfl (by omega) (by omega)

theorem reaches_R_odd_BL {h : ℕ} (hh : 4 ≤ h) (b c : ℕ)
    (hb0 : h ≤ b) (hb : b < 2 * h + 1) (hc0 : 1 ≤ c) (hch : c < h) :
    Reaches (2 * h + 1) (mkState (2 * h + 1) 0 b c)
      (mkState (2 * h + 1) 0 (R_odd h (b, c)).1 (R_odd h (b, c)).2) := by
  have hm : 6 ≤ 2 * h + 1 := by omega
  have hm1 : 1 ≤ h := by omega
  unfold R_odd; dsimp
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_pos ⟨hb0, hch⟩]
  by_cases hbh : b = h
  · subst b; simp only [↓reduceIte]
    have r1 := reaches_to (phase_LHL_nodig (m := 2 * h + 1) (a := 0) (b := h) (c := c)
      (k := h - c) hm (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun t ht => by omega))
      (h - c) (2 * h - c) c (by omega) (by omega) rfl
    have r2 := step3_reaches (m := 2 * h + 1) (h - c) (2 * h - c) c (h - c) (2 * h + 1 - c) c
      (by omega) (by omega) (by omega) (by omega)
      (Or.inl ⟨by rw [marked_odd_iff hm1]; exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩), rfl⟩)
      (Or.inr ⟨by rw [marked_odd_iff hm1]; omega, by omega⟩)
      (Or.inl ⟨by rw [marked_odd_iff hm1]; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩), rfl⟩)
    have r3 := reaches_to (phase_LHL_nodig (m := 2 * h + 1) (a := h - c) (b := 2 * h + 1 - c)
      (c := c) (k := c - 1) hm (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun t ht => by omega))
      (h - 1) (2 * h) c (by omega) (by omega) rfl
    have r4 := step3_reaches (m := 2 * h + 1) (h - 1) (2 * h) c h (2 * h) (c + 1)
      (by omega) (by omega) (by omega) (by omega)
      (Or.inr ⟨by rw [marked_odd_iff hm1]; omega, by omega⟩)
      (Or.inl ⟨by rw [marked_odd_iff hm1]; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩), rfl⟩)
      (Or.inr ⟨by rw [marked_odd_iff hm1]; omega, by omega⟩)
    have r5 := reaches_to (phase_HHL_nodig (m := 2 * h + 1) (a := h) (b := 2 * h) (c := c + 1)
      (k := h - 1 - c) hm (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun t ht => by omega) (fun t ht => by omega))
      (2 * h - 1 - c) (2 * h) h (by omega) rfl (by omega)
    have r6 := exit_odd_b_top_ch hh (a := 2 * h - 1 - c) (by omega) (by omega)
    exact reaches_to (((((r1.trans r2).trans r3).trans r4).trans r5).trans r6)
      0 (h + 1) (2 * h + 1 - 2 - c) rfl rfl (by omega)
  simp only [hbh, ↓reduceIte]
  by_cases hsum : b + c = 2 * h
  · simp only [hsum, ↓reduceIte]
    exact step3_reaches (m := 2 * h + 1) 0 b c 0 (b + 1) c hb (by omega) (by omega) (by omega)
      (Or.inl ⟨by rw [marked_odd_iff hm1]; exact Or.inr (Or.inr ⟨by omega, hb, by omega⟩), rfl⟩)
      (Or.inr ⟨by rw [marked_odd_iff hm1]; omega, rfl⟩)
      (Or.inl ⟨by rw [marked_odd_iff hm1]; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩), rfl⟩)
  simp only [hsum, ↓reduceIte]
  by_cases hslt : b + c < 2 * h
  · simp only [hslt, ↓reduceIte]
    have r1 := reaches_to (phase_LHL_nodig (m := 2 * h + 1) (a := 0) (b := b) (c := c)
      (k := 2 * h - b - c) hm (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun t ht => by omega))
      (2 * h - b - c) (2 * h - c) c (by omega) (by omega) rfl
    have r2 := step3_reaches (m := 2 * h + 1) (2 * h - b - c) (2 * h - c) c
      (2 * h - b - c) (2 * h + 1 - c) c (by omega) (by omega) (by omega) (by omega)
      (Or.inl ⟨by rw [marked_odd_iff hm1]; exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩), rfl⟩)
      (Or.inr ⟨by rw [marked_odd_iff hm1]; omega, by omega⟩)
      (Or.inl ⟨by rw [marked_odd_iff hm1]; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩), rfl⟩)
    have r3 := reaches_to (phase_LHL_nodig (m := 2 * h + 1) (a := 2 * h - b - c)
      (b := 2 * h + 1 - c) (c := c) (k := c - 1) hm (by omega) (by omega) (by omega)
      (by omega) (by omega) (fun t ht => by omega))
      (2 * h - 1 - b) (2 * h) c (by omega) (by omega) rfl
    have r4 := exit_from_b_top (m := 2 * h + 1) (2 * h - 1 - b) c hm (by omega) (by omega)
      (by rw [marked_odd_iff hm1]; omega) (by rw [marked_odd_iff hm1]; omega)
      (by rw [marked_odd_iff hm1]; omega)
    have hm0 : ¬ marked (2 * h + 1) 0 (c + 1) := by rw [marked_odd_iff hm1]; omega
    simp only [hm0, ↓reduceIte] at r4
    exact reaches_to (((r1.trans r2).trans r3).trans r4) 0 (c + 1) (2 * h + 1 - b) rfl rfl (by omega)
  · simp only [hslt, ↓reduceIte]
    have r1 := reaches_to (phase_LHL_nodig (m := 2 * h + 1) (a := 0) (b := b) (c := c)
      (k := 2 * h - b) hm (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun t ht => by omega))
      (2 * h - b) (2 * h) c (by omega) (by omega) rfl
    have r2 := exit_from_b_top (m := 2 * h + 1) (2 * h - b) c hm (by omega) (by omega)
      (by rw [marked_odd_iff hm1]; omega) (by rw [marked_odd_iff hm1]; omega)
      (by rw [marked_odd_iff hm1]; omega)
    have hm0 : ¬ marked (2 * h + 1) 0 (c + 1) := by rw [marked_odd_iff hm1]; omega
    simp only [hm0, ↓reduceIte] at r2
    exact reaches_to (r1.trans r2) 0 (c + 1) (2 * h + 1 + 1 - b) rfl rfl (by omega)

theorem reaches_R_odd_BR {h : ℕ} (hh : 4 ≤ h) (b c : ℕ)
    (hb0 : h ≤ b) (hb : b < 2 * h + 1) (hc0 : h ≤ c) (hc : c < 2 * h) :
    Reaches (2 * h + 1) (mkState (2 * h + 1) 0 b c)
      (mkState (2 * h + 1) 0 (R_odd h (b, c)).1 (R_odd h (b, c)).2) := by
  have hm : 6 ≤ 2 * h + 1 := by omega
  have hm1 : 1 ≤ h := by omega
  unfold R_odd; dsimp
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  by_cases hbh : b = h
  · subst b; simp only [↓reduceIte]
    by_cases hch : c = h
    · subst c; simp only [↓reduceIte]
      have r1 := reaches_to (phase_LHH_nodig (m := 2 * h + 1) (a := 0) (b := h) (c := h)
        (k := h - 1) hm (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun t ht => by omega))
        (h - 1) (2 * h - 1) h (by omega) (by omega) rfl
      have r2 := reaches_to (phase_HHH (m := 2 * h + 1) (a := h - 1) (b := 2 * h - 1) (c := h)
        (k := 1) hm (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        h (2 * h) (h + 1) (by omega) (by omega) (by omega)
      have r3 := exit_from_b_top (m := 2 * h + 1) h (h + 1) hm (by omega) (by omega)
        (by rw [marked_odd_iff hm1]; omega) (by rw [marked_odd_iff hm1]; omega)
        (by rw [marked_odd_iff hm1]; omega)
      have hm0 : marked (2 * h + 1) 0 (h + 1 + 1) := by
        rw [marked_odd_iff hm1]; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)
      simp only [hm0, ↓reduceIte] at r3
      exact reaches_to ((r1.trans r2).trans r3) 0 (h + 2) (h + 1) rfl (by omega) rfl
    simp only [hch, ↓reduceIte]
    by_cases hcm3 : c = 2 * h - 2
    · subst c; simp only [show 2 * h - 2 = 2 * h + 1 - 3 by omega, ↓reduceIte]
      have r1 := reaches_to (phase_LHH_nodig (m := 2 * h + 1) (a := 0) (b := h) (c := 2 * h - 2)
        (k := 1) hm (by omega) (by omega) (by omega) (by omega) (by omega) (fun t ht => by omega))
        1 (h + 1) (2 * h - 2) (by omega) (by omega) rfl
      have r2 := step3_reaches (m := 2 * h + 1) 1 (h + 1) (2 * h - 2) 2 (h + 1) (2 * h - 2)
        (by omega) (by omega) (by omega) (by omega)
        (Or.inr ⟨by rw [marked_odd_iff hm1]; omega, rfl⟩)
        (Or.inl ⟨by rw [marked_odd_iff hm1]; exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩), rfl⟩)
        (Or.inl ⟨by rw [marked_odd_iff hm1]; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩), rfl⟩)
      have r3 := reaches_to (phase_LHH_nodig (m := 2 * h + 1) (a := 2) (b := h + 1) (c := 2 * h - 2)
        (k := h - 3) hm (by omega) (by omega) (by omega) (by omega) (by omega) (fun t ht => by omega))
        (h - 1) (2 * h - 2) (2 * h - 2) (by omega) (by omega) rfl
      have r4 := reaches_to (phase_HHH (m := 2 * h + 1) (a := h - 1) (b := 2 * h - 2) (c := 2 * h - 2)
        (k := 2) hm (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (h + 1) (2 * h) (2 * h) (by omega) (by omega) (by omega)
      have r5 := exit_from_b_top_c_top (m := 2 * h + 1) (h + 1) hm (by omega)
        (by rw [marked_odd_iff hm1]; omega)
      exact reaches_to ((((r1.trans r2).trans r3).trans r4).trans r5) 0 0 (h + 3) rfl rfl (by omega)
    simp only [show ¬ c = 2 * h + 1 - 3 by omega, ↓reduceIte]
    by_cases hcm2 : c = 2 * h - 1
    · subst c; simp only [show 2 * h - 1 = 2 * h + 1 - 2 by omega, ↓reduceIte]
      have r1 := step3_reaches (m := 2 * h + 1) 0 h (2 * h - 1) 1 h (2 * h - 1)
        (by omega) (by omega) (by omega) (by omega)
        (Or.inr ⟨by rw [marked_odd_iff hm1]; omega, rfl⟩)
        (Or.inl ⟨by rw [marked_odd_iff hm1]; exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩), rfl⟩)
        (Or.inl ⟨by rw [marked_odd_iff hm1]; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩), rfl⟩)
      have r2 := reaches_to (phase_LHH_nodig (m := 2 * h + 1) (a := 1) (b := h) (c := 2 * h - 1)
        (k := h - 2) hm (by omega) (by omega) (by omega) (by omega) (by omega) (fun t ht => by omega))
        (h - 1) (2 * h - 2) (2 * h - 1) (by omega) (by omega) rfl
      have r3 := reaches_to (phase_HHH (m := 2 * h + 1) (a := h - 1) (b := 2 * h - 2) (c := 2 * h - 1)
        (k := 1) hm (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        h (2 * h - 1) (2 * h) (by omega) (by omega) (by omega)
      have s1 := step_mkState_unmarked (m := 2 * h + 1) (b := 2 * h - 1) (c := 2 * h)
        h (by omega) (by omega) (by rw [marked_odd_iff hm1]; omega)
      have s2 := step_mkState_unmarked (m := 2 * h + 1) (b := 2 * h) (c := h + 1)
        (2 * h - 1) (by omega) (by omega) (by rw [marked_odd_iff hm1]; omega)
      rw [show 2 * h - 1 + 1 = 2 * h by omega] at s2
      have s3 := step_mkState_unmarked_wrap_odd h (b := h + 1) (c := 2 * h)
        (by omega) (by omega) (by rw [marked_odd_iff hm1]; omega)
      have s4 := step_mkState_marked (m := 2 * h + 1) (b := 2 * h) (c := 0)
        (h + 1) (by omega) (by omega)
        (by rw [marked_odd_iff hm1]; exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))
      have s5 := step_mkState_marked (m := 2 * h + 1) (b := 0) (c := h + 1)
        (2 * h) (by omega) (by omega)
        (by rw [marked_odd_iff hm1]; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩))
      have r4 : Reaches (2 * h + 1) (mkState (2 * h + 1) h (2 * h - 1) (2 * h))
          (mkState (2 * h + 1) 0 (h + 1) (2 * h)) :=
        ⟨5, by simp [Function.iterate_succ_apply, s1, s2, s3, s4, s5]⟩
      exact ((r1.trans r2).trans r3).trans r4
    · simp only [show ¬ c = 2 * h + 1 - 2 by omega, ↓reduceIte]
      have r1 := reaches_to (phase_LHH_nodig (m := 2 * h + 1) (a := 0) (b := h) (c := c)
        (k := 2 * h - 1 - c) hm (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun t ht => by omega))
        (2 * h - 1 - c) (3 * h - 1 - c) c (by omega) (by omega) rfl
      have r2 := step3_reaches (m := 2 * h + 1) (2 * h - 1 - c) (3 * h - 1 - c) c
        (2 * h - c) (3 * h - 1 - c) c (by omega) (by omega) (by omega) (by omega)
        (Or.inr ⟨by rw [marked_odd_iff hm1]; omega, by omega⟩)
        (Or.inl ⟨by rw [marked_odd_iff hm1]; exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩), rfl⟩)
        (Or.inl ⟨by rw [marked_odd_iff hm1]; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩), rfl⟩)
      have r3 := reaches_to (phase_LHH_nodig (m := 2 * h + 1) (a := 2 * h - c) (b := 3 * h - 1 - c)
        (c := c) (k := c - h - 1) hm (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun t ht => by omega))
        (h - 1) (2 * h - 2) c (by omega) (by omega) rfl
      have r4 := reaches_to (phase_HHH (m := 2 * h + 1) (a := h - 1) (b := 2 * h - 2) (c := c)
        (k := 2) hm (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (h + 1) (2 * h) (c + 2) (by omega) (by omega) (by omega)
      have r5 := exit_from_b_top (m := 2 * h + 1) (h + 1) (c + 2) hm (by omega) (by omega)
        (by rw [marked_odd_iff hm1]; omega) (by rw [marked_odd_iff hm1]; omega)
        (by rw [marked_odd_iff hm1]; omega)
      have hm0 : marked (2 * h + 1) 0 (c + 2 + 1) := by
        rw [marked_odd_iff hm1]; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)
      simp only [hm0, ↓reduceIte] at r5
      exact reaches_to ((((r1.trans r2).trans r3).trans r4).trans r5)
        0 (c + 3) (h + 2) rfl (by omega) (by omega)
  simp only [hbh, ↓reduceIte]
  by_cases hbp1 : b = h + 1
  · subst b; simp only [↓reduceIte]
    by_cases hch : c = h
    · subst c; simp only [↓reduceIte]
      have r1 := reaches_to (phase_LHH_nodig (m := 2 * h + 1) (a := 0) (b := h + 1) (c := h)
        (k := h - 1) hm (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun t ht => by omega))
        (h - 1) (2 * h) h (by omega) (by omega) rfl
      have r2 := exit_odd_b_top_ch hh (a := h - 1) (by omega) (by omega)
      exact r1.trans r2
    simp only [hch, ↓reduceIte]
    by_cases hcm2 : c = 2 * h - 1
    · subst c; simp only [show 2 * h - 1 = 2 * h + 1 - 2 by omega, ↓reduceIte]
      have r1 := step3_reaches (m := 2 * h + 1) 0 (h + 1) (2 * h - 1) 1 (h + 1) (2 * h - 1)
        (by omega) (by omega) (by omega) (by omega)
        (Or.inr ⟨by rw [marked_odd_iff hm1]; omega, rfl⟩)
        (Or.inl ⟨by rw [marked_odd_iff hm1]; exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩), rfl⟩)
        (Or.inl ⟨by rw [marked_odd_iff hm1]; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩), rfl⟩)
      have r2 := reaches_to (phase_LHH_nodig (m := 2 * h + 1) (a := 1) (b := h + 1) (c := 2 * h - 1)
        (k := h - 2) hm (by omega) (by omega) (by omega) (by omega) (by omega) (fun t ht => by omega))
        (h - 1) (2 * h - 1) (2 * h - 1) (by omega) (by omega) rfl
      have r3 := reaches_to (phase_HHH (m := 2 * h + 1) (a := h - 1) (b := 2 * h - 1) (c := 2 * h - 1)
        (k := 1) hm (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        h (2 * h) (2 * h) (by omega) (by omega) (by omega)
      have r4 := exit_from_b_top_c_top (m := 2 * h + 1) h hm (by omega)
        (by rw [marked_odd_iff hm1]; omega)
      exact reaches_to (((r1.trans r2).trans r3).trans r4) 0 0 (h + 2) rfl rfl (by omega)
    · simp only [show ¬ c = 2 * h + 1 - 2 by omega, ↓reduceIte]
      have r1 := reaches_to (phase_LHH_nodig (m := 2 * h + 1) (a := 0) (b := h + 1) (c := c)
        (k := 2 * h - 1 - c) hm (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun t ht => by omega))
        (2 * h - 1 - c) (3 * h - c) c (by omega) (by omega) rfl
      have r2 := step3_reaches (m := 2 * h + 1) (2 * h - 1 - c) (3 * h - c) c
        (2 * h - c) (3 * h - c) c (by omega) (by omega) (by omega) (by omega)
        (Or.inr ⟨by rw [marked_odd_iff hm1]; omega, by omega⟩)
        (Or.inl ⟨by rw [marked_odd_iff hm1]; exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩), rfl⟩)
        (Or.inl ⟨by rw [marked_odd_iff hm1]; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩), rfl⟩)
      have r3 := reaches_to (phase_LHH_nodig (m := 2 * h + 1) (a := 2 * h - c) (b := 3 * h - c)
        (c := c) (k := c - h - 1) hm (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun t ht => by omega))
        (h - 1) (2 * h - 1) c (by omega) (by omega) rfl
      have r4 := reaches_to (phase_HHH (m := 2 * h + 1) (a := h - 1) (b := 2 * h - 1) (c := c)
        (k := 1) hm (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        h (2 * h) (c + 1) (by omega) (by omega) (by omega)
      have r5 := exit_from_b_top (m := 2 * h + 1) h (c + 1) hm (by omega) (by omega)
        (by rw [marked_odd_iff hm1]; omega) (by rw [marked_odd_iff hm1]; omega)
        (by rw [marked_odd_iff hm1]; omega)
      have hm0 : marked (2 * h + 1) 0 (c + 1 + 1) := by
        rw [marked_odd_iff hm1]; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)
      simp only [hm0, ↓reduceIte] at r5
      exact reaches_to ((((r1.trans r2).trans r3).trans r4).trans r5)
        0 (c + 2) (h + 1) rfl (by omega) rfl
  simp only [hbp1, ↓reduceIte]
  by_cases hch : c = h
  · subst c; simp only [↓reduceIte]
    by_cases hbt : b = 2 * h
    · subst b; simp only [↓reduceIte]
      have s1 := step_mkState_marked (m := 2 * h + 1) (b := 2 * h) (c := h) 0 (by omega) (by omega)
        (by rw [marked_odd_iff hm1]; exact Or.inl ⟨rfl, rfl⟩)
      have s2 := step_mkState_unmarked_wrap_odd h (b := h) (c := 0) (by omega) (by omega)
        (by rw [marked_odd_iff hm1]; omega)
      have s3 := step_mkState_unmarked (m := 2 * h + 1) (b := 0) (c := 0) h (by omega) (by omega)
        (by rw [marked_odd_iff hm1]; omega)
      exact ⟨3, by simp [Function.iterate_succ_apply, s1, s2, s3]⟩
    · simp only [hbt, ↓reduceIte]
      have r1 := reaches_to (phase_LHH_nodig (m := 2 * h + 1) (a := 0) (b := b) (c := h)
        (k := 2 * h - b) hm (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun t ht => by omega))
        (2 * h - b) (2 * h) h (by omega) (by omega) rfl
      have r2 := exit_odd_b_top_ch hh (a := 2 * h - b) (by omega) (by omega)
      exact reaches_to (r1.trans r2) 0 (h + 1) (2 * h + 1 - 1 - b) rfl rfl (by omega)
  simp only [hch, ↓reduceIte]
  by_cases hclt : c + 1 < b
  · simp only [hclt, ↓reduceIte]
    have r1 := reaches_to (phase_LHH_nodig (m := 2 * h + 1) (a := 0) (b := b) (c := c)
      (k := 2 * h - b) hm (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun t ht => by omega))
      (2 * h - b) (2 * h) c (by omega) (by omega) rfl
    have r2 := exit_from_b_top (m := 2 * h + 1) (2 * h - b) c hm (by omega) (by omega)
      (by rw [marked_odd_iff hm1]; omega) (by rw [marked_odd_iff hm1]; omega)
      (by rw [marked_odd_iff hm1]; omega)
    have hm0 : marked (2 * h + 1) 0 (c + 1) := by
      rw [marked_odd_iff hm1]; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)
    simp only [hm0, ↓reduceIte] at r2
    exact reaches_to (r1.trans r2) 0 (c + 1) (2 * h + 1 - b) rfl rfl (by omega)
  simp only [hclt, ↓reduceIte]
  by_cases hceq : c + 1 = b
  · have r1 := reaches_to (phase_LHH_nodig (m := 2 * h + 1) (a := 0) (b := b) (c := c)
      (k := 2 * h - b) hm (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun t ht => by omega))
      (2 * h - b) (2 * h) c (by omega) (by omega) rfl
    have r2 := step3_reaches (m := 2 * h + 1) (2 * h - b) (2 * h) c (2 * h + 1 - b) (2 * h) c
      (by omega) (by omega) (by omega) (by omega)
      (Or.inr ⟨by rw [marked_odd_iff hm1]; omega, by omega⟩)
      (Or.inl ⟨by rw [marked_odd_iff hm1]; exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩), rfl⟩)
      (Or.inl ⟨by rw [marked_odd_iff hm1]; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩), rfl⟩)
    have r3 := exit_from_b_top (m := 2 * h + 1) (2 * h + 1 - b) c hm (by omega) (by omega)
      (by rw [marked_odd_iff hm1]; omega) (by rw [marked_odd_iff hm1]; omega)
      (by rw [marked_odd_iff hm1]; omega)
    have hm0 : marked (2 * h + 1) 0 (c + 1) := by
      rw [marked_odd_iff hm1]; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)
    simp only [hm0, ↓reduceIte] at r3
    exact reaches_to ((r1.trans r2).trans r3) 0 (c + 1) (2 * h + 1 + 1 - b) rfl rfl (by omega)
  · have r1 := reaches_to (phase_LHH_nodig (m := 2 * h + 1) (a := 0) (b := b) (c := c)
      (k := 2 * h - 1 - c) hm (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun t ht => by omega))
      (2 * h - 1 - c) (b + (2 * h - 1 - c)) c (by omega) rfl rfl
    have r2 := step3_reaches (m := 2 * h + 1) (2 * h - 1 - c) (b + (2 * h - 1 - c)) c
      (2 * h - c) (b + (2 * h - 1 - c)) c (by omega) (by omega) (by omega) (by omega)
      (Or.inr ⟨by rw [marked_odd_iff hm1]; omega, by omega⟩)
      (Or.inl ⟨by rw [marked_odd_iff hm1]; exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩), rfl⟩)
      (Or.inl ⟨by rw [marked_odd_iff hm1]; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩), rfl⟩)
    have r3 := reaches_to (phase_LHH_nodig (m := 2 * h + 1) (a := 2 * h - c)
      (b := b + (2 * h - 1 - c)) (c := c) (k := c + 1 - b) hm (by omega) (by omega) (by omega)
      (by omega) (by omega) (fun t ht => by omega))
      (2 * h + 1 - b) (2 * h) c (by omega) (by omega) rfl
    have r4 := exit_from_b_top (m := 2 * h + 1) (2 * h + 1 - b) c hm (by omega) (by omega)
      (by rw [marked_odd_iff hm1]; omega) (by rw [marked_odd_iff hm1]; omega)
      (by rw [marked_odd_iff hm1]; omega)
    have hm0 : marked (2 * h + 1) 0 (c + 1) := by
      rw [marked_odd_iff hm1]; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)
    simp only [hm0, ↓reduceIte] at r4
    exact reaches_to (((r1.trans r2).trans r3).trans r4) 0 (c + 1) (2 * h + 1 + 1 - b) rfl rfl (by omega)

theorem reaches_R_odd {h : ℕ} (hh : 4 ≤ h) (b c : ℕ) (hb : b < 2 * h + 1) (hc : c < 2 * h + 1) :
    Reaches (2 * h + 1) (mkState (2 * h + 1) 0 b c)
      (mkState (2 * h + 1) 0 (R_odd h (b, c)).1 (R_odd h (b, c)).2) := by
  have hm : 6 ≤ 2 * h + 1 := by omega
  have hm1 : 1 ≤ h := by omega
  by_cases hb0 : b = 0
  · subst b; unfold R_odd; dsimp
    by_cases hc0 : c = 0
    · subst c; simp only [↓reduceIte]
      have hmk : ¬ marked (2 * h + 1) 0 0 := by rw [marked_odd_iff hm1]; omega
      exact Reaches.of_step_eq (step_mkState_unmarked 0 (by omega) (by omega) hmk)
    simp only [hc0, ↓reduceIte]
    by_cases hch : c ≤ h
    · simp only [hch, ↓reduceIte]
      have hmk : ¬ marked (2 * h + 1) 0 c := by rw [marked_odd_iff hm1]; omega
      exact Reaches.of_step_eq (step_mkState_unmarked 0 (by omega) hc hmk)
    · simp only [hch, ↓reduceIte]
      have hmk : marked (2 * h + 1) 0 c := by
        rw [marked_odd_iff hm1]; exact Or.inr (Or.inl ⟨by omega, by omega, hc, by omega⟩)
      exact Reaches.of_step_eq (step_mkState_marked 0 (by omega) hc hmk)
  by_cases hc0 : c = 0
  · subst c; unfold R_odd; dsimp
    rw [if_neg hb0]
    by_cases hbt : b = 2 * h
    · subst b; simp only [↓reduceIte]
      have hmk1 : marked (2 * h + 1) (2 * h) 0 := by
        rw [marked_odd_iff hm1]; exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)
      have hmk2 : ¬ marked (2 * h + 1) 0 0 := by rw [marked_odd_iff hm1]; omega
      have s1 := step_mkState_marked (b := 2 * h) (c := 0) 0 (by omega) (by omega) hmk1
      have s2 := step_mkState_unmarked_wrap_odd h (b := 0) (c := 0) (by omega) (by omega) hmk2
      exact ⟨2, by simp [Function.iterate_succ_apply, s1, s2]⟩
    · simp only [hbt, ↓reduceIte]
      have hmk1 : ¬ marked (2 * h + 1) b 0 := by rw [marked_odd_iff hm1]; omega
      have hmk2 : ¬ marked (2 * h + 1) 0 1 := by rw [marked_odd_iff hm1]; omega
      have s1 := step_mkState_unmarked (b := b) (c := 0) 0 hb (by omega) hmk1
      have s2 := step_mkState_unmarked (b := 0) (c := 1) b (by omega) (by omega) hmk2
      exact ⟨2, by simp [Function.iterate_succ_apply, s1, s2]⟩
  by_cases hct : c = 2 * h
  · subst c; unfold R_odd; dsimp
    rw [if_neg hb0, if_neg (by omega), if_pos rfl]
    by_cases hbh : b < h
    · simp only [hbh, ↓reduceIte]
      have hmk1 : marked (2 * h + 1) b (2 * h) := by
        rw [marked_odd_iff hm1]; exact Or.inr (Or.inl ⟨hbh, by omega, by omega, by omega⟩)
      have hmk2 : marked (2 * h + 1) (2 * h) 0 := by
        rw [marked_odd_iff hm1]; exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)
      have hmk3 : ¬ marked (2 * h + 1) 0 b := by rw [marked_odd_iff hm1]; omega
      have s1 := step_mkState_marked (b := b) (c := 2 * h) 0 hb (by omega) hmk1
      have s2 := step_mkState_marked (b := 2 * h) (c := 0) b (by omega) (by omega) hmk2
      have s3 := step_mkState_unmarked_wrap_odd h (b := 0) (c := b) (by omega) hb hmk3
      exact ⟨3, by simp [Function.iterate_succ_apply, s1, s2, s3]⟩
    simp only [hbh, ↓reduceIte]
    by_cases hbe : b = h
    · subst b; simp only [↓reduceIte]
      have r1 := reaches_to (phase_LHH_nodig (m := 2 * h + 1) (a := 0) (b := h) (c := 2 * h)
        (k := h - 1) hm (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun t ht => by omega)) (h - 1) (2 * h - 1) (2 * h) (by omega) (by omega) rfl
      have s1 := step_mkState_unmarked (m := 2 * h + 1) (b := 2 * h - 1) (c := 2 * h)
        (h - 1) (by omega) (by omega) (by rw [marked_odd_iff hm1]; omega)
      rw [show h - 1 + 1 = h by omega] at s1
      have s2 := step_mkState_marked (m := 2 * h + 1) (b := 2 * h) (c := h)
        (2 * h - 1) (by omega) (by omega)
        (by rw [marked_odd_iff hm1]; exact Or.inl ⟨rfl, rfl⟩)
      have s3 := step_mkState_unmarked_wrap_odd h (b := h) (c := 2 * h - 1)
        (by omega) (by omega) (by rw [marked_odd_iff hm1]; omega)
      have s4 := step_mkState_unmarked (m := 2 * h + 1) (b := 2 * h - 1) (c := 0)
        h (by omega) (by omega) (by rw [marked_odd_iff hm1]; omega)
      have s5 := step_mkState_marked (m := 2 * h + 1) (b := 0) (c := h + 1)
        (2 * h - 1) (by omega) (by omega)
        (by rw [marked_odd_iff hm1]; exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩))
      have r2 : Reaches (2 * h + 1) (mkState (2 * h + 1) (h - 1) (2 * h - 1) (2 * h))
          (mkState (2 * h + 1) 0 (h + 1) (2 * h - 1)) :=
        ⟨5, by simp [Function.iterate_succ_apply, s1, s2, s3, s4, s5]⟩
      exact reaches_to (r1.trans r2) 0 (h + 1) (2 * h + 1 - 2) rfl rfl (by omega)
    simp only [hbe, ↓reduceIte]
    by_cases hbp1 : b = h + 1
    · subst b; simp only [↓reduceIte]
      have r1 := reaches_to (phase_LHH_nodig (m := 2 * h + 1) (a := 0) (b := h + 1) (c := 2 * h)
        (k := h - 1) hm (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun t ht => by omega)) (h - 1) (2 * h) (2 * h) (by omega) (by omega) rfl
      have s1 := step_mkState_unmarked (m := 2 * h + 1) (b := 2 * h) (c := 2 * h)
        (h - 1) (by omega) (by omega) (by rw [marked_odd_iff hm1]; omega)
      rw [show h - 1 + 1 = h by omega] at s1
      have s2 := step_mkState_marked (m := 2 * h + 1) (b := 2 * h) (c := h)
        (2 * h) (by omega) (by omega)
        (by rw [marked_odd_iff hm1]; exact Or.inl ⟨rfl, rfl⟩)
      have s3 := step_mkState_unmarked_wrap_odd h (b := h) (c := 2 * h)
        (by omega) (by omega) (by rw [marked_odd_iff hm1]; omega)
      have s4 := step_mkState_marked (m := 2 * h + 1) (b := 2 * h) (c := 0)
        h (by omega) (by omega)
        (by rw [marked_odd_iff hm1]; exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))
      have s5 := step_mkState_unmarked_wrap_odd h (b := 0) (c := h)
        (by omega) (by omega) (by rw [marked_odd_iff hm1]; omega)
      have r2 : Reaches (2 * h + 1) (mkState (2 * h + 1) (h - 1) (2 * h) (2 * h))
          (mkState (2 * h + 1) 0 h 0) :=
        ⟨5, by simp [Function.iterate_succ_apply, s1, s2, s3, s4, s5]⟩
      exact r1.trans r2
    · simp only [hbp1, ↓reduceIte]
      have r1 := reaches_to (phase_LHH_nodig (m := 2 * h + 1) (a := 0) (b := b) (c := 2 * h)
        (k := 2 * h - b) hm (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun t ht => by omega)) (2 * h - b) (2 * h) (2 * h) (by omega) (by omega) rfl
      have r2 := exit_from_b_top_c_top (m := 2 * h + 1) (2 * h - b) hm (by omega)
        (by rw [marked_odd_iff hm1]; omega)
      exact reaches_to (r1.trans r2) 0 0 (2 * h + 1 + 1 - b) rfl rfl (by omega)
  by_cases hTR : b < h ∧ h ≤ c
  · unfold R_odd; dsimp
    rw [if_neg hb0, if_neg hc0, if_neg hct, if_pos hTR]
    exact step3_reaches (m := 2 * h + 1) 0 b c 0 (b + 1) (c + 1) hb hc (by omega) (by omega)
      (Or.inl ⟨by rw [marked_odd_iff hm1]; exact Or.inr (Or.inl ⟨hTR.1, hTR.2, hc, by omega⟩), rfl⟩)
      (Or.inr ⟨by rw [marked_odd_iff hm1]; omega, rfl⟩)
      (Or.inr ⟨by rw [marked_odd_iff hm1]; omega, rfl⟩)
  by_cases hTL : b < h ∧ c < h
  · exact reaches_R_odd_TL hh b c (by omega) hTL.1 (by omega) hTL.2
  by_cases hBL : h ≤ b ∧ c < h
  · exact reaches_R_odd_BL hh b c hBL.1 hb (by omega) hBL.2
  · exact reaches_R_odd_BR hh b c (by omega) hb (by omega) (by omega)

/-! ### Section 5: Complete Proof of `main_odd` for `m = 2 * h + 1` (`h ≥ 4`) -/

def ReachesO (h : ℕ) (p q : ℕ × ℕ) : Prop :=
  ∃ n : ℕ, (R_odd h)^[n] p = q

theorem ReachesO.refl {h : ℕ} (p : ℕ × ℕ) : ReachesO h p p := ⟨0, rfl⟩

theorem ReachesO.trans {h : ℕ} {p q r : ℕ × ℕ}
    (h1 : ReachesO h p q) (h2 : ReachesO h q r) : ReachesO h p r := by
  rcases h1 with ⟨n1, hn1⟩
  rcases h2 with ⟨n2, hn2⟩
  exact ⟨n2 + n1, by rw [Function.iterate_add_apply, hn1, hn2]⟩

theorem ReachesO.of_step_eq {h : ℕ} {p q : ℕ × ℕ} (heq : R_odd h p = q) :
    ReachesO h p q := ⟨1, by simpa using heq⟩

theorem reaches_of_reachesO {h : ℕ} (hh : 4 ≤ h) {p q : ℕ × ℕ}
    (hb : p.1 < 2 * h + 1) (hc : p.2 < 2 * h + 1) (hr : ReachesO h p q) :
    Reaches (2 * h + 1) (mkState (2 * h + 1) 0 p.1 p.2) (mkState (2 * h + 1) 0 q.1 q.2) := by
  rcases hr with ⟨n, rfl⟩
  induction n generalizing p with
  | zero => exact Reaches.refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have hlt := R_odd_lt hh hb hc
    exact (reaches_R_odd hh p.1 p.2 hb hc).trans (ih hlt.1 hlt.2)

/-! #### Fast Evaluation Lemmas for `R_odd` -/

theorem R_odd_b0_c0 {h : ℕ} : R_odd h (0, 0) = (0, 1) := by
  unfold R_odd; simp

theorem R_odd_b0_L (h c : ℕ) (hc0 : 1 ≤ c) (hch : c ≤ h) : R_odd h (0, c) = (c, 1) := by
  unfold R_odd; dsimp
  rw [if_neg (by omega), if_pos hch]

theorem R_odd_b0_H (h c : ℕ) (hch : h < c) : R_odd h (0, c) = (c, 0) := by
  unfold R_odd; dsimp
  rw [if_neg (by omega), if_neg (by omega)]

theorem R_odd_c0_top {h : ℕ} (hh : 4 ≤ h) : R_odd h (2 * h, 0) = (0, 0) := by
  unfold R_odd; dsimp
  rw [if_neg (by omega), if_pos rfl]

theorem R_odd_c0 (h b : ℕ) (hb0 : 1 ≤ b) (hbm : b < 2 * h) : R_odd h (b, 0) = (1, b + 1) := by
  unfold R_odd; dsimp
  rw [if_neg (by omega), if_neg (by omega)]

theorem R_odd_cm1_L {h : ℕ} (hh : 4 ≤ h) (b : ℕ) (hb0 : 1 ≤ b) (hbh : b < h) :
    R_odd h (b, 2 * h) = (b, 0) := by
  unfold R_odd; dsimp
  rw [if_neg (by omega), if_neg (by omega), if_pos rfl, if_pos hbh]

theorem R_odd_cm1_h {h : ℕ} (hh : 4 ≤ h) : R_odd h (h, 2 * h) = (h + 1, 2 * h - 1) := by
  unfold R_odd; dsimp
  rw [if_neg (by omega), if_neg (by omega), if_pos rfl, if_neg (by omega), if_pos rfl]
  exact Prod.ext rfl (by omega)

theorem R_odd_cm1_hp1 {h : ℕ} (hh : 4 ≤ h) : R_odd h (h + 1, 2 * h) = (h, 0) := by
  unfold R_odd; dsimp
  rw [if_neg (by omega), if_pos rfl, if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem R_odd_cm1_H {h : ℕ} (hh : 4 ≤ h) (b : ℕ) (hb2 : h + 2 ≤ b) :
    R_odd h (b, 2 * h) = (0, 2 * h + 2 - b) := by
  unfold R_odd; dsimp
  rw [if_neg (by omega), if_neg (by omega), if_pos rfl,
    if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem R_odd_TR {h : ℕ} (_hh : 4 ≤ h) (b c : ℕ) (hb0 : 1 ≤ b) (hbh : b < h)
    (hc0 : h ≤ c) (hcm : c < 2 * h) : R_odd h (b, c) = (b + 1, c + 1) := by
  unfold R_odd; dsimp
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨hbh, hc0⟩]

theorem R_odd_TL_1le2 {h : ℕ} (hh : 4 ≤ h) (c : ℕ) (hc0 : 1 ≤ c) (hc2 : c ≤ 2) :
    R_odd h (1, c) = (2 * h, 2 * h + 1 - c) := by
  unfold R_odd; dsimp
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos ⟨by omega, by omega⟩, if_pos hc2]

theorem R_odd_TL_1ge3 {h : ℕ} (hh : 4 ≤ h) (c : ℕ) (hc3 : 3 ≤ c) (hch : c < h) :
    R_odd h (1, c) = (0, 2 * h + 3 - c) := by
  unfold R_odd; dsimp
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos ⟨by omega, hch⟩, if_neg (by omega)]

theorem R_odd_TL_le {h : ℕ} (_hh : 4 ≤ h) (b c : ℕ) (hb2 : 2 ≤ b) (hbh : b < h)
    (hc0 : 1 ≤ c) (hch : c < h) (hcb : c ≤ b + 1) :
    R_odd h (b, c) = (2 * h + 1 - b, 2 * h + 1 - c) := by
  unfold R_odd; dsimp
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos ⟨hbh, hch⟩, if_neg (by omega), if_pos hcb]

theorem R_odd_TL_gt {h : ℕ} (_hh : 4 ≤ h) (b c : ℕ) (hb2 : 2 ≤ b) (hbh : b < h)
    (hcb : b + 2 ≤ c) (hch : c < h) :
    R_odd h (b, c) = (2 * h + 2 - b, 2 * h + 2 - c) := by
  unfold R_odd; dsimp
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos ⟨hbh, hch⟩, if_neg (by omega), if_neg (by omega)]

theorem R_odd_BL_h {h : ℕ} (hh : 4 ≤ h) (c : ℕ) (hc0 : 1 ≤ c) (hch : c < h) :
    R_odd h (h, c) = (h + 1, 2 * h - 1 - c) := by
  unfold R_odd; dsimp
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_pos ⟨le_rfl, hch⟩, if_pos rfl]
  exact Prod.ext rfl (by omega)

theorem R_odd_BL_diag {h : ℕ} (_hh : 4 ≤ h) (b c : ℕ) (_hhb : h < b)
    (hc0 : 1 ≤ c) (hch : c < h) (hsum : b + c = 2 * h) :
    R_odd h (b, c) = (b + 1, c) := by
  unfold R_odd; dsimp
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, hch⟩,
    if_neg (by omega), if_pos hsum]

theorem R_odd_BL_lt {h : ℕ} (_hh : 4 ≤ h) (b c : ℕ) (hhb : h < b)
    (hc0 : 1 ≤ c) (hch : c < h) (hsum : b + c < 2 * h) :
    R_odd h (b, c) = (c + 1, 2 * h + 1 - b) := by
  unfold R_odd; dsimp
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, hch⟩,
    if_neg (by omega), if_neg (by omega), if_pos hsum]

theorem R_odd_BL_gt {h : ℕ} (_hh : 4 ≤ h) (b c : ℕ) (hhb : h < b)
    (hc0 : 1 ≤ c) (hch : c < h) (hsum : 2 * h < b + c) :
    R_odd h (b, c) = (c + 1, 2 * h + 2 - b) := by
  unfold R_odd; dsimp
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, hch⟩,
    if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem R_odd_BR_hh {h : ℕ} (hh : 4 ≤ h) : R_odd h (h, h) = (h + 2, h + 1) := by
  unfold R_odd; dsimp
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl, if_pos rfl]

theorem R_odd_BR_h_m3 {h : ℕ} (hh : 4 ≤ h) : R_odd h (h, 2 * h - 2) = (0, h + 3) := by
  unfold R_odd; dsimp
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos rfl, if_neg (by omega), if_pos (by omega)]

theorem R_odd_BR_h_m2 {h : ℕ} (hh : 4 ≤ h) : R_odd h (h, 2 * h - 1) = (h + 1, 2 * h) := by
  unfold R_odd; dsimp
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos rfl, if_neg (by omega), if_neg (by omega), if_pos (by omega)]

theorem R_odd_BR_h_int {h : ℕ} (hh : 4 ≤ h) (c : ℕ) (hch : h < c) (hcm : c < 2 * h - 2) :
    R_odd h (h, c) = (c + 3, h + 2) := by
  unfold R_odd; dsimp
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos rfl, if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem R_odd_BR_hp1_h {h : ℕ} (hh : 4 ≤ h) : R_odd h (h + 1, h) = (h + 1, h - 1) := by
  unfold R_odd; dsimp
  rw [if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos rfl, if_pos rfl]

theorem R_odd_BR_hp1_m2 {h : ℕ} (hh : 4 ≤ h) : R_odd h (h + 1, 2 * h - 1) = (0, h + 2) := by
  unfold R_odd; dsimp
  rw [if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos rfl, if_neg (by omega), if_pos (by omega)]

theorem R_odd_BR_hp1_int {h : ℕ} (hh : 4 ≤ h) (c : ℕ) (hch : h < c) (hcm : c < 2 * h - 1) :
    R_odd h (h + 1, c) = (c + 2, h + 1) := by
  unfold R_odd; dsimp
  rw [if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos rfl, if_neg (by omega), if_neg (by omega)]

theorem R_odd_BR_top_h {h : ℕ} (hh : 4 ≤ h) : R_odd h (2 * h, h) = (0, h + 1) := by
  unfold R_odd; dsimp
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_pos rfl, if_pos rfl]

theorem R_odd_BR_ch {h : ℕ} (hh : 4 ≤ h) (b : ℕ) (hb2 : h + 2 ≤ b) (hbm : b < 2 * h) :
    R_odd h (b, h) = (h + 1, 2 * h - b) := by
  unfold R_odd; dsimp
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_pos rfl, if_neg (by omega)]

theorem R_odd_BR_lt {h : ℕ} (_hh : 4 ≤ h) (b c : ℕ) (hb2 : h + 2 ≤ b)
    (hc0 : h < c) (hclt : c + 1 < b) (hcm : c < 2 * h) :
    R_odd h (b, c) = (c + 1, 2 * h + 1 - b) := by
  unfold R_odd; dsimp
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hclt]

theorem R_odd_BR_ge {h : ℕ} (_hh : 4 ≤ h) (b c : ℕ) (hb2 : h + 2 ≤ b)
    (hc0 : h < c) (hcm : c < 2 * h) (hge : b ≤ c + 1) :
    R_odd h (b, c) = (c + 1, 2 * h + 2 - b) := by
  unfold R_odd; dsimp
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-! #### Macro-Lemmas on `R_odd` -/

theorem odd_TR_climb {h : ℕ} (hh : 4 ≤ h) :
    ∀ k b c : ℕ, 1 ≤ b → b + k ≤ h → h ≤ c → c + k ≤ 2 * h →
      ReachesO h (b, c) (b + k, c + k) := by
  intro k
  induction k with
  | zero => intro b c _ _ _ _; exact ReachesO.refl _
  | succ k ih =>
    intro b c hb0 hbk hch hck
    have h1 := ReachesO.of_step_eq (R_odd_TR hh b c hb0 (by omega) hch (by omega))
    have h2 := ih (b + 1) (c + 1) (by omega) (by omega) (by omega) (by omega)
    rw [show b + 1 + k = b + (k + 1) by omega, show c + 1 + k = c + (k + 1) by omega] at h2
    exact h1.trans h2

theorem odd_spine_step2_low {h r j : ℕ} (hh : 4 ≤ h)
    (hr0 : h + 2 ≤ r) (hrm : r < 2 * h + 1)
    (hj0 : 2 * h + 2 - r ≤ j) (hj1 : j ≤ h - 2) :
    ReachesO h (r, j) (r, j + 2) := by
  have s1 := ReachesO.of_step_eq (R_odd_BL_gt hh r j (by omega) (by omega) (by omega) (by omega))
  have s2 := ReachesO.of_step_eq (R_odd_TL_le hh (j + 1) (2 * h + 2 - r) (by omega) (by omega)
    (by omega) (by omega) (by omega))
  rw [show 2 * h + 1 - (j + 1) = 2 * h - j by omega,
    show 2 * h + 1 - (2 * h + 2 - r) = r - 1 by omega] at s2
  have s3 := ReachesO.of_step_eq (R_odd_BR_ge hh (2 * h - j) (r - 1) (by omega) (by omega)
    (by omega) (by omega))
  rw [show r - 1 + 1 = r by omega, show 2 * h + 2 - (2 * h - j) = j + 2 by omega] at s3
  exact (s1.trans s2).trans s3

theorem odd_spine_step2_high {h r j : ℕ} (hh : 4 ≤ h)
    (hr0 : h + 2 ≤ r) (hrm : r < 2 * h + 1)
    (hj0 : h + 1 ≤ j) (hj1 : j + 4 ≤ r) :
    ReachesO h (r, j) (r, j + 2) := by
  have s1 := ReachesO.of_step_eq (R_odd_BR_lt hh r j hr0 (by omega) (by omega) (by omega))
  have s2 := ReachesO.of_step_eq (R_odd_BL_lt hh (j + 1) (2 * h + 1 - r) (by omega) (by omega)
    (by omega) (by omega))
  rw [show 2 * h + 1 - r + 1 = 2 * h + 2 - r by omega,
    show 2 * h + 1 - (j + 1) = 2 * h - j by omega] at s2
  have s3 := ReachesO.of_step_eq (R_odd_TL_gt hh (2 * h + 2 - r) (2 * h - j) (by omega) (by omega)
    (by omega) (by omega))
  rw [show 2 * h + 2 - (2 * h + 2 - r) = r by omega,
    show 2 * h + 2 - (2 * h - j) = j + 2 by omega] at s3
  exact (s1.trans s2).trans s3

theorem odd_spine_climb_low {h r : ℕ} (hh : 4 ≤ h) (hr0 : h + 2 ≤ r) (hrm : r < 2 * h + 1) :
    ∀ k j : ℕ, 2 * h + 2 - r ≤ j → j + 2 * k ≤ h →
      ReachesO h (r, j) (r, j + 2 * k) := by
  intro k
  induction k with
  | zero => intro j _ _; simpa using ReachesO.refl _
  | succ k ih =>
    intro j hj0 hjk
    have s1 := odd_spine_step2_low hh hr0 hrm hj0 (by omega)
    have s2 := ih (j + 2) (by omega) (by omega)
    rw [show j + 2 + 2 * k = j + 2 * (k + 1) by omega] at s2
    exact s1.trans s2

theorem odd_spine_climb_high {h r : ℕ} (hh : 4 ≤ h) (hr0 : h + 2 ≤ r) (hrm : r < 2 * h + 1) :
    ∀ k j : ℕ, h + 1 ≤ j → j + 2 * k ≤ r - 2 →
      ReachesO h (r, j) (r, j + 2 * k) := by
  intro k
  induction k with
  | zero => intro j _ _; simpa using ReachesO.refl _
  | succ k ih =>
    intro j hj0 hjk
    have s1 := odd_spine_step2_high hh hr0 hrm hj0 (by omega)
    have s2 := ih (j + 2) (by omega) (by omega)
    rw [show j + 2 + 2 * k = j + 2 * (k + 1) by omega] at s2
    exact s1.trans s2

theorem odd_spine_exit_r3 {h r : ℕ} (hh : 4 ≤ h) (hr0 : h + 4 ≤ r) (hrm : r < 2 * h + 1) :
    ReachesO h (r, r - 3) (r - 1, r - 2) := by
  have s1 := ReachesO.of_step_eq (R_odd_BR_lt hh r (r - 3) (by omega) (by omega) (by omega) (by omega))
  rw [show r - 3 + 1 = r - 2 by omega] at s1
  have s2 := ReachesO.of_step_eq (R_odd_BL_lt hh (r - 2) (2 * h + 1 - r) (by omega) (by omega)
    (by omega) (by omega))
  rw [show 2 * h + 1 - r + 1 = 2 * h + 2 - r by omega,
    show 2 * h + 1 - (r - 2) = 2 * h + 3 - r by omega] at s2
  have s3 := ReachesO.of_step_eq (R_odd_TL_le hh (2 * h + 2 - r) (2 * h + 3 - r) (by omega)
    (by omega) (by omega) (by omega) (by omega))
  rw [show 2 * h + 1 - (2 * h + 2 - r) = r - 1 by omega,
    show 2 * h + 1 - (2 * h + 3 - r) = r - 2 by omega] at s3
  exact (s1.trans s2).trans s3

theorem odd_spine_exit_r2 {h r : ℕ} (hh : 4 ≤ h) (hr0 : h + 3 ≤ r) (hrm : r < 2 * h + 1) :
    ReachesO h (r, r - 2) (r - 1, r - 1) := by
  have s1 := ReachesO.of_step_eq (R_odd_BR_lt hh r (r - 2) (by omega) (by omega) (by omega) (by omega))
  rw [show r - 2 + 1 = r - 1 by omega] at s1
  have s2 := ReachesO.of_step_eq (R_odd_BL_diag hh (r - 1) (2 * h + 1 - r) (by omega) (by omega)
    (by omega) (by omega))
  rw [show r - 1 + 1 = r by omega] at s2
  have s3 := ReachesO.of_step_eq (R_odd_BL_gt hh r (2 * h + 1 - r) (by omega) (by omega)
    (by omega) (by omega))
  rw [show 2 * h + 1 - r + 1 = 2 * h + 2 - r by omega] at s3
  have s4 := ReachesO.of_step_eq (R_odd_TL_le hh (2 * h + 2 - r) (2 * h + 2 - r) (by omega)
    (by omega) (by omega) (by omega) (by omega))
  rw [show 2 * h + 1 - (2 * h + 2 - r) = r - 1 by omega] at s4
  exact ((s1.trans s2).trans s3).trans s4

theorem odd_hp1_h_to_hh {h : ℕ} (hh : 4 ≤ h) : ReachesO h (h + 1, h) (h, h) := by
  have s1 := ReachesO.of_step_eq (R_odd_BR_hp1_h hh)
  have s2 := ReachesO.of_step_eq (R_odd_BL_diag hh (h + 1) (h - 1) (by omega) (by omega)
    (by omega) (by omega))
  have s3 := ReachesO.of_step_eq (R_odd_BL_gt hh (h + 2) (h - 1) (by omega) (by omega)
    (by omega) (by omega))
  rw [show h - 1 + 1 = h by omega, show 2 * h + 2 - (h + 2) = h by omega] at s3
  rw [show h + 1 + 1 = h + 2 by omega] at s2
  exact (s1.trans s2).trans s3

theorem odd_spine_hm1_h3 {h : ℕ} (hh : 4 ≤ h) : ReachesO h (h + 3, h - 1) (h, h) := by
  have s1 := ReachesO.of_step_eq (R_odd_BL_gt hh (h + 3) (h - 1) (by omega) (by omega)
    (by omega) (by omega))
  rw [show h - 1 + 1 = h by omega, show 2 * h + 2 - (h + 3) = h - 1 by omega] at s1
  have s2 := ReachesO.of_step_eq (R_odd_BL_h hh (h - 1) (by omega) (by omega))
  rw [show 2 * h - 1 - (h - 1) = h by omega] at s2
  exact (s1.trans s2).trans (odd_hp1_h_to_hh hh)

theorem odd_spine_hm1_h4 {h : ℕ} (hh : 4 ≤ h) : ReachesO h (h + 4, h - 1) (h + 1, h + 1) := by
  have s1 := ReachesO.of_step_eq (R_odd_BL_gt hh (h + 4) (h - 1) (by omega) (by omega)
    (by omega) (by omega))
  rw [show h - 1 + 1 = h by omega, show 2 * h + 2 - (h + 4) = h - 2 by omega] at s1
  have s2 := ReachesO.of_step_eq (R_odd_BL_h hh (h - 2) (by omega) (by omega))
  rw [show 2 * h - 1 - (h - 2) = h + 1 by omega] at s2
  exact s1.trans s2

theorem odd_spine_hm1_ge5 {h r : ℕ} (hh : 4 ≤ h) (hr0 : h + 5 ≤ r) (hrm : r < 2 * h + 1) :
    ReachesO h (r, h - 1) (r - 1, h + 1) := by
  have s1 := ReachesO.of_step_eq (R_odd_BL_gt hh r (h - 1) (by omega) (by omega)
    (by omega) (by omega))
  rw [show h - 1 + 1 = h by omega] at s1
  have s2 := ReachesO.of_step_eq (R_odd_BL_h hh (2 * h + 2 - r) (by omega) (by omega))
  rw [show 2 * h - 1 - (2 * h + 2 - r) = r - 3 by omega] at s2
  have s3 := ReachesO.of_step_eq (R_odd_BR_hp1_int hh (r - 3) (by omega) (by omega))
  rw [show r - 3 + 2 = r - 1 by omega] at s3
  exact (s1.trans s2).trans s3

theorem odd_spine_h_m2 {h : ℕ} (hh : 4 ≤ h) : ReachesO h (2 * h - 1, h) (0, h + 3) := by
  have s1 := ReachesO.of_step_eq (R_odd_BR_ch hh (2 * h - 1) (by omega) (by omega))
  rw [show 2 * h - (2 * h - 1) = 1 by omega] at s1
  have s2 := ReachesO.of_step_eq (R_odd_BL_lt hh (h + 1) 1 (by omega) le_rfl (by omega) (by omega))
  rw [show 2 * h + 1 - (h + 1) = h by omega] at s2
  have s3 := odd_TR_climb hh (h - 2) 2 h (by omega) (by omega) le_rfl (by omega)
  rw [show 2 + (h - 2) = h by omega, show h + (h - 2) = 2 * h - 2 by omega] at s3
  have s4 := ReachesO.of_step_eq (R_odd_BR_h_m3 hh)
  exact ((s1.trans s2).trans s3).trans s4

theorem odd_spine_h_int {h r : ℕ} (hh : 4 ≤ h) (hr0 : h + 2 ≤ r) (hr1 : r ≤ 2 * h - 2) :
    ReachesO h (r, h) (r + 2, h + 2) := by
  have s1 := ReachesO.of_step_eq (R_odd_BR_ch hh r hr0 (by omega))
  have s2 := ReachesO.of_step_eq (R_odd_BL_lt hh (h + 1) (2 * h - r) (by omega) (by omega)
    (by omega) (by omega))
  rw [show 2 * h - r + 1 = 2 * h + 1 - r by omega, show 2 * h + 1 - (h + 1) = h by omega] at s2
  have s3 := odd_TR_climb hh (r - h - 1) (2 * h + 1 - r) h (by omega) (by omega) le_rfl (by omega)
  rw [show 2 * h + 1 - r + (r - h - 1) = h by omega,
    show h + (r - h - 1) = r - 1 by omega] at s3
  have s4 := ReachesO.of_step_eq (R_odd_BR_h_int hh (r - 1) (by omega) (by omega))
  rw [show r - 1 + 3 = r + 2 by omega] at s4
  exact ((s1.trans s2).trans s3).trans s4

theorem odd_hp1_hp1_to_hp2_hp2 {h : ℕ} (hh : 4 ≤ h) :
    ReachesO h (h + 1, h + 1) (h + 2, h + 2) := by
  have s1 := ReachesO.of_step_eq (R_odd_BR_hp1_int hh (h + 1) (by omega) (by omega))
  rw [show h + 1 + 2 = h + 3 by omega] at s1
  have s2 := ReachesO.of_step_eq (R_odd_BR_lt hh (h + 3) (h + 1) (by omega) (by omega)
    (by omega) (by omega))
  rw [show h + 1 + 1 = h + 2 by omega, show 2 * h + 1 - (h + 3) = h - 2 by omega] at s2
  have s3 := ReachesO.of_step_eq (R_odd_BL_diag hh (h + 2) (h - 2) (by omega) (by omega)
    (by omega) (by omega))
  rw [show h + 2 + 1 = h + 3 by omega] at s3
  have s4 := ReachesO.of_step_eq (R_odd_BL_gt hh (h + 3) (h - 2) (by omega) (by omega)
    (by omega) (by omega))
  rw [show h - 2 + 1 = h - 1 by omega, show 2 * h + 2 - (h + 3) = h - 1 by omega] at s4
  have s5 := ReachesO.of_step_eq (R_odd_TL_le hh (h - 1) (h - 1) (by omega) (by omega)
    (by omega) (by omega) (by omega))
  rw [show 2 * h + 1 - (h - 1) = h + 2 by omega] at s5
  exact (((s1.trans s2).trans s3).trans s4).trans s5

/-! #### Landmark Chains on `D_0` and `D_1` for `R_odd` -/

theorem odd_D1_even_step {h r : ℕ} (hh : 4 ≤ h)
    (hr0 : h + 2 ≤ r) (hr1 : r ≤ 2 * h - 2) (hpar : (r - h) % 2 = 0) :
    ReachesO h (r, r - 1) (r + 1, r + 1) := by
  have s1 := ReachesO.of_step_eq (R_odd_BR_ge hh r (r - 1) hr0 (by omega) (by omega) (by omega))
  rw [show r - 1 + 1 = r by omega] at s1
  have s2 := odd_spine_climb_low hh hr0 (by omega) ((r - h - 2) / 2) (2 * h + 2 - r)
    le_rfl (by omega)
  rw [show 2 * h + 2 - r + 2 * ((r - h - 2) / 2) = h by omega] at s2
  have s3 := odd_spine_h_int hh hr0 hr1
  have s4 := odd_spine_climb_high hh (r := r + 2) (by omega) (by omega)
    ((r - h - 2) / 2) (h + 2) (by omega) (by omega)
  rw [show h + 2 + 2 * ((r - h - 2) / 2) = r by omega] at s4
  have s5 := odd_spine_exit_r2 hh (r := r + 2) (by omega) (by omega)
  rw [show r + 2 - 2 = r by omega, show r + 2 - 1 = r + 1 by omega] at s5
  exact (((s1.trans s2).trans s3).trans s4).trans s5

theorem odd_D0_odd_step {h r : ℕ} (hh : 4 ≤ h)
    (hr0 : h + 3 ≤ r) (hr1 : r ≤ 2 * h - 1) (hpar : (r - h) % 2 = 1) :
    ReachesO h (r, r) (r - 1, r - 1) := by
  by_cases hr3 : r = h + 3
  · subst r
    have s1 := ReachesO.of_step_eq (R_odd_BR_ge hh (h + 3) (h + 3) (by omega) (by omega)
      (by omega) (by omega))
    rw [show h + 3 + 1 = h + 4 by omega, show 2 * h + 2 - (h + 3) = h - 1 by omega] at s1
    rw [show h + 3 - 1 = h + 2 by omega]
    exact (s1.trans (odd_spine_hm1_h4 hh)).trans (odd_hp1_hp1_to_hp2_hp2 hh)
  · have s1 := ReachesO.of_step_eq (R_odd_BR_ge hh r r (by omega) (by omega) (by omega) (by omega))
    have s2 := odd_spine_climb_low hh (r := r + 1) (by omega) (by omega)
      ((r - h - 3) / 2) (2 * h + 2 - r) (by omega) (by omega)
    rw [show 2 * h + 2 - r + 2 * ((r - h - 3) / 2) = h - 1 by omega] at s2
    have s3 := odd_spine_hm1_ge5 hh (r := r + 1) (by omega) (by omega)
    rw [show r + 1 - 1 = r by omega] at s3
    have s4 := odd_spine_climb_high hh (r := r) (by omega) (by omega)
      ((r - h - 3) / 2) (h + 1) le_rfl (by omega)
    rw [show h + 1 + 2 * ((r - h - 3) / 2) = r - 2 by omega] at s4
    have s5 := odd_spine_exit_r2 hh (r := r) (by omega) (by omega)
    exact (((s1.trans s2).trans s3).trans s4).trans s5

theorem odd_D0_even_step {h r : ℕ} (hh : 4 ≤ h)
    (hr0 : h + 2 ≤ r) (hr1 : r ≤ 2 * h - 3) (hpar : (r - h) % 2 = 0) :
    ReachesO h (r, r) (r + 2, r + 1) := by
  have s1 := ReachesO.of_step_eq (R_odd_BR_ge hh r r hr0 (by omega) (by omega) (by omega))
  have s2 := odd_spine_climb_low hh (r := r + 1) (by omega) (by omega)
    ((r - h - 2) / 2) (2 * h + 2 - r) (by omega) (by omega)
  rw [show 2 * h + 2 - r + 2 * ((r - h - 2) / 2) = h by omega] at s2
  have s3 := odd_spine_h_int hh (r := r + 1) (by omega) (by omega)
  rw [show r + 1 + 2 = r + 3 by omega] at s3
  have s4 := odd_spine_climb_high hh (r := r + 3) (by omega) (by omega)
    ((r - h - 2) / 2) (h + 2) (by omega) (by omega)
  rw [show h + 2 + 2 * ((r - h - 2) / 2) = r by omega] at s4
  have s5 := odd_spine_exit_r3 hh (r := r + 3) (by omega) (by omega)
  rw [show r + 3 - 3 = r by omega, show r + 3 - 1 = r + 2 by omega,
    show r + 3 - 2 = r + 1 by omega] at s5
  exact (((s1.trans s2).trans s3).trans s4).trans s5

theorem odd_D1_top_even {h : ℕ} (hh : 4 ≤ h) (heven : h % 2 = 0) :
    ReachesO h (2 * h, 2 * h - 1) (0, h + 1) := by
  have s1 := ReachesO.of_step_eq (R_odd_BR_ge hh (2 * h) (2 * h - 1) (by omega) (by omega)
    (by omega) (by omega))
  rw [show 2 * h - 1 + 1 = 2 * h by omega, show 2 * h + 2 - 2 * h = 2 by omega] at s1
  have s2 := odd_spine_climb_low hh (r := 2 * h) (by omega) (by omega) ((h - 2) / 2) 2
    (by omega) (by omega)
  rw [show 2 + 2 * ((h - 2) / 2) = h by omega] at s2
  have s3 := ReachesO.of_step_eq (R_odd_BR_top_h hh)
  exact (s1.trans s2).trans s3

theorem odd_D1_m2_odd {h : ℕ} (hh : 4 ≤ h) (hodd : h % 2 = 1) :
    ReachesO h (2 * h - 1, 2 * h - 2) (0, h + 3) := by
  have s1 := ReachesO.of_step_eq (R_odd_BR_ge hh (2 * h - 1) (2 * h - 2) (by omega) (by omega)
    (by omega) (by omega))
  rw [show 2 * h - 2 + 1 = 2 * h - 1 by omega, show 2 * h + 2 - (2 * h - 1) = 3 by omega] at s1
  have s2 := odd_spine_climb_low hh (r := 2 * h - 1) (by omega) (by omega) ((h - 3) / 2) 3
    (by omega) (by omega)
  rw [show 3 + 2 * ((h - 3) / 2) = h by omega] at s2
  exact (s1.trans s2).trans (odd_spine_h_m2 hh)

theorem odd_D0_m2_odd {h : ℕ} (hh : 4 ≤ h) (hodd : h % 2 = 1) :
    ReachesO h (2 * h - 1, 2 * h - 1) (0, h + 1) := by
  have s1 := ReachesO.of_step_eq (R_odd_BR_ge hh (2 * h - 1) (2 * h - 1) (by omega) (by omega)
    (by omega) (by omega))
  rw [show 2 * h - 1 + 1 = 2 * h by omega, show 2 * h + 2 - (2 * h - 1) = 3 by omega] at s1
  have s2 := odd_spine_climb_low hh (r := 2 * h) (by omega) (by omega) ((h - 3) / 2) 3
    (by omega) (by omega)
  rw [show 3 + 2 * ((h - 3) / 2) = h by omega] at s2
  have s3 := ReachesO.of_step_eq (R_odd_BR_top_h hh)
  exact (s1.trans s2).trans s3

theorem odd_D0_m3_even {h : ℕ} (hh : 4 ≤ h) (heven : h % 2 = 0) :
    ReachesO h (2 * h - 2, 2 * h - 2) (0, h + 3) := by
  have s1 := ReachesO.of_step_eq (R_odd_BR_ge hh (2 * h - 2) (2 * h - 2) (by omega) (by omega)
    (by omega) (by omega))
  rw [show 2 * h - 2 + 1 = 2 * h - 1 by omega, show 2 * h + 2 - (2 * h - 2) = 4 by omega] at s1
  have s2 := odd_spine_climb_low hh (r := 2 * h - 1) (by omega) (by omega) ((h - 4) / 2) 4
    (by omega) (by omega)
  rw [show 4 + 2 * ((h - 4) / 2) = h by omega] at s2
  exact (s1.trans s2).trans (odd_spine_h_m2 hh)

theorem odd_D_even_to_0h3 {h : ℕ} (hh : 4 ≤ h) :
    ∀ d r : ℕ, h + 2 ≤ r → r ≤ 2 * h - 1 → (r - h) % 2 = 0 → 2 * h - 1 - r = d →
      ReachesO h (r, r - 1) (0, h + 3) ∧ (r ≤ 2 * h - 2 → ReachesO h (r, r) (0, h + 3)) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro r hr0 hr1 hpar hd
    by_cases hrm1 : r = 2 * h - 1
    · subst r
      exact ⟨odd_D1_m2_odd hh (by omega), fun hle => by omega⟩
    by_cases hrm2 : r = 2 * h - 2
    · subst r
      have hD0 : ReachesO h (2 * h - 2, 2 * h - 2) (0, h + 3) := odd_D0_m3_even hh (by omega)
      have hD1 : ReachesO h (2 * h - 2, 2 * h - 2 - 1) (0, h + 3) := by
        have s1 := odd_D1_even_step hh (r := 2 * h - 2) (by omega) le_rfl (by omega)
        have s2 := odd_D0_odd_step hh (r := 2 * h - 2 + 1) (by omega) (by omega) (by omega)
        rw [show 2 * h - 2 + 1 - 1 = 2 * h - 2 by omega] at s2
        exact (s1.trans s2).trans hD0
      exact ⟨hD1, fun _ => hD0⟩
    · have hnext := ih (2 * h - 1 - (r + 2)) (by omega) (r + 2) (by omega) (by omega) (by omega) rfl
      have hD0 : ReachesO h (r, r) (0, h + 3) := by
        have s1 := odd_D0_even_step hh hr0 (by omega) hpar
        rw [show r + 2 - 1 = r + 1 by omega] at hnext
        exact s1.trans hnext.1
      have hD1 : ReachesO h (r, r - 1) (0, h + 3) := by
        have s1 := odd_D1_even_step hh hr0 (by omega) hpar
        have s2 := odd_D0_odd_step hh (r := r + 1) (by omega) (by omega) (by omega)
        rw [show r + 1 - 1 = r by omega] at s2
        exact (s1.trans s2).trans hD0
      exact ⟨hD1, fun _ => hD0⟩

theorem odd_hh_to_0h3 {h : ℕ} (hh : 4 ≤ h) : ReachesO h (h, h) (0, h + 3) := by
  have s1 := ReachesO.of_step_eq (R_odd_BR_hh hh)
  have s2 := (odd_D_even_to_0h3 hh _ (h + 2) le_rfl (by omega) (by omega) rfl).1
  rw [show h + 2 - 1 = h + 1 by omega] at s2
  exact s1.trans s2

theorem odd_D1_odd_to_hh {h : ℕ} (hh : 4 ≤ h) :
    ∀ r : ℕ, h + 3 ≤ r → r < 2 * h + 1 → (r - h) % 2 = 1 →
      ReachesO h (r, r - 1) (h, h) := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hr0 hrm hpar
    have s1 := ReachesO.of_step_eq (R_odd_BR_ge hh r (r - 1) (by omega) (by omega)
      (by omega) (by omega))
    rw [show r - 1 + 1 = r by omega] at s1
    have s2 := odd_spine_climb_low hh (r := r) (by omega) hrm
      ((r - h - 3) / 2) (2 * h + 2 - r) le_rfl (by omega)
    rw [show 2 * h + 2 - r + 2 * ((r - h - 3) / 2) = h - 1 by omega] at s2
    by_cases hr3 : r = h + 3
    · subst r; exact (s1.trans s2).trans (odd_spine_hm1_h3 hh)
    · have s3 := odd_spine_hm1_ge5 hh (r := r) (by omega) hrm
      have s4 := odd_spine_climb_high hh (r := r - 1) (by omega) (by omega)
        ((r - h - 5) / 2) (h + 1) le_rfl (by omega)
      rw [show h + 1 + 2 * ((r - h - 5) / 2) = (r - 1) - 3 by omega] at s4
      have s5 := odd_spine_exit_r3 hh (r := r - 1) (by omega) (by omega)
      rw [show r - 1 - 1 = r - 2 by omega, show r - 1 - 2 = r - 3 by omega] at s5
      have s6 := ih (r - 2) (by omega) (by omega) (by omega) (by omega)
      rw [show r - 2 - 1 = r - 3 by omega] at s6
      exact ((((s1.trans s2).trans s3).trans s4).trans s5).trans s6

theorem odd_D0_all_to_Lambda {h : ℕ} (hh : 4 ≤ h) (r : ℕ) (hr0 : h ≤ r) (hrm : r < 2 * h + 1) :
    ∃ c' < 2 * h + 1, ReachesO h (r, r) (0, c') := by
  by_cases hrh : r = h
  · subst r; exact ⟨h + 3, by omega, odd_hh_to_0h3 hh⟩
  by_cases hr1 : r = h + 1
  · subst r
    have s1 := odd_hp1_hp1_to_hp2_hp2 hh
    have s2 := (odd_D_even_to_0h3 hh _ (h + 2) le_rfl (by omega) (by omega) rfl).2 (by omega)
    exact ⟨h + 3, by omega, s1.trans s2⟩
  by_cases hrt : r = 2 * h
  · subst r
    have s1 := ReachesO.of_step_eq (R_odd_cm1_H hh (2 * h) (by omega))
    rw [show 2 * h + 2 - 2 * h = 2 by omega] at s1
    exact ⟨2, by omega, s1⟩
  by_cases hpar : (r - h) % 2 = 0
  · by_cases hrm2 : r = 2 * h - 1
    · subst r; exact ⟨h + 1, by omega, odd_D0_m2_odd hh (by omega)⟩
    · exact ⟨h + 3, by omega, (odd_D_even_to_0h3 hh _ r (by omega) (by omega) hpar rfl).2 (by omega)⟩
  · have s1 := odd_D0_odd_step hh (r := r) (by omega) (by omega) (by omega)
    have s2 := (odd_D_even_to_0h3 hh _ (r - 1) (by omega) (by omega) (by omega) rfl).2 (by omega)
    exact ⟨h + 3, by omega, s1.trans s2⟩

theorem odd_D1_all_to_Lambda {h : ℕ} (hh : 4 ≤ h) (r : ℕ) (hr0 : h + 1 ≤ r) (hrm : r < 2 * h + 1) :
    ∃ c' < 2 * h + 1, ReachesO h (r, r - 1) (0, c') := by
  by_cases hr1 : r = h + 1
  · subst r
    rw [show h + 1 - 1 = h by omega]
    exact ⟨h + 3, by omega, (odd_hp1_h_to_hh hh).trans (odd_hh_to_0h3 hh)⟩
  by_cases hpar : (r - h) % 2 = 0
  · by_cases hrt : r = 2 * h
    · subst r; exact ⟨h + 1, by omega, odd_D1_top_even hh (by omega)⟩
    · exact ⟨h + 3, by omega, (odd_D_even_to_0h3 hh _ r (by omega) (by omega) hpar rfl).1⟩
  · exact ⟨h + 3, by omega, (odd_D1_odd_to_hh hh r (by omega) hrm (by omega)).trans (odd_hh_to_0h3 hh)⟩

theorem odd_spine_high_to_Lambda {h : ℕ} (hh : 4 ≤ h) (r j : ℕ)
    (hr0 : h + 2 ≤ r) (hrm : r < 2 * h + 1) (hj0 : h + 1 ≤ j) (hj1 : j ≤ r - 2) :
    ∃ c' < 2 * h + 1, ReachesO h (r, j) (0, c') := by
  by_cases hpar : (r - 2 - j) % 2 = 0
  · have s1 := odd_spine_climb_high hh hr0 hrm ((r - 2 - j) / 2) j hj0 (by omega)
    rw [show j + 2 * ((r - 2 - j) / 2) = r - 2 by omega] at s1
    have s2 := odd_spine_exit_r2 hh (by omega) hrm
    rcases odd_D0_all_to_Lambda hh (r - 1) (by omega) (by omega) with ⟨c', hc', s3⟩
    exact ⟨c', hc', (s1.trans s2).trans s3⟩
  · have s1 := odd_spine_climb_high hh hr0 hrm ((r - 3 - j) / 2) j hj0 (by omega)
    rw [show j + 2 * ((r - 3 - j) / 2) = r - 3 by omega] at s1
    have s2 := odd_spine_exit_r3 hh (by omega) hrm
    rcases odd_D1_all_to_Lambda hh (r - 1) (by omega) (by omega) with ⟨c', hc', s3⟩
    rw [show r - 1 - 1 = r - 2 by omega] at s3
    exact ⟨c', hc', (s1.trans s2).trans s3⟩

theorem odd_spine_to_Lambda {h : ℕ} (hh : 4 ≤ h) (r j : ℕ)
    (hr0 : h + 2 ≤ r) (hrm : r < 2 * h + 1) (hj0 : 2 * h + 2 - r ≤ j) (hj1 : j ≤ r - 2) :
    ∃ c' < 2 * h + 1, ReachesO h (r, j) (0, c') := by
  by_cases hjH : h + 1 ≤ j
  · exact odd_spine_high_to_Lambda hh r j hr0 hrm hjH hj1
  by_cases hpar : (h - j) % 2 = 0
  · have s1 := odd_spine_climb_low hh hr0 hrm ((h - j) / 2) j hj0 (by omega)
    rw [show j + 2 * ((h - j) / 2) = h by omega] at s1
    by_cases hrt : r = 2 * h
    · subst r; exact ⟨h + 1, by omega, s1.trans (ReachesO.of_step_eq (R_odd_BR_top_h hh))⟩
    by_cases hrm2 : r = 2 * h - 1
    · subst r; exact ⟨h + 3, by omega, s1.trans (odd_spine_h_m2 hh)⟩
    · have s2 := odd_spine_h_int hh hr0 (by omega)
      rcases odd_spine_high_to_Lambda hh (r + 2) (h + 2) (by omega) (by omega)
        (by omega) (by omega) with ⟨c', hc', s3⟩
      exact ⟨c', hc', (s1.trans s2).trans s3⟩
  · have s1 := odd_spine_climb_low hh hr0 hrm ((h - 1 - j) / 2) j hj0 (by omega)
    rw [show j + 2 * ((h - 1 - j) / 2) = h - 1 by omega] at s1
    by_cases hr3 : r = h + 3
    · subst r
      exact ⟨h + 3, by omega, (s1.trans (odd_spine_hm1_h3 hh)).trans (odd_hh_to_0h3 hh)⟩
    by_cases hr4 : r = h + 4
    · subst r
      rcases odd_D0_all_to_Lambda hh (h + 1) (by omega) (by omega) with ⟨c', hc', s3⟩
      exact ⟨c', hc', (s1.trans (odd_spine_hm1_h4 hh)).trans s3⟩
    · have s2 := odd_spine_hm1_ge5 hh (by omega) hrm
      rcases odd_spine_high_to_Lambda hh (r - 1) (h + 1) (by omega) (by omega)
        le_rfl (by omega) with ⟨c', hc', s3⟩
      exact ⟨c', hc', (s1.trans s2).trans s3⟩

theorem odd_wedge_to_Lambda {h : ℕ} (hh : 4 ≤ h) (b c : ℕ)
    (hb0 : h + 1 ≤ b) (hbm : b < 2 * h + 1) (hc0 : 2 * h + 2 - b ≤ c) (hc1 : c ≤ b) :
    ∃ c' < 2 * h + 1, ReachesO h (b, c) (0, c') := by
  by_cases hcb : c = b
  · subst c; exact odd_D0_all_to_Lambda hh b (by omega) hbm
  by_cases hcb1 : c = b - 1
  · subst c; exact odd_D1_all_to_Lambda hh b hb0 hbm
  · exact odd_spine_to_Lambda hh b c (by omega) hbm hc0 (by omega)

/-! #### Acyclic DAG into `Core` for `R_odd` -/

theorem odd_BR_to_Lambda {h : ℕ} (hh : 4 ≤ h) (b c : ℕ)
    (hb0 : h ≤ b) (hbm : b < 2 * h + 1) (hc0 : h ≤ c) (hcm : c < 2 * h + 1) :
    ∃ c' < 2 * h + 1, ReachesO h (b, c) (0, c') := by
  have r_h_m1 : ReachesO h (h, 2 * h) (0, h + 2) :=
    (ReachesO.of_step_eq (R_odd_cm1_h hh)).trans (ReachesO.of_step_eq (R_odd_BR_hp1_m2 hh))
  have r_hp1_m1 : ReachesO h (h + 1, 2 * h) (0, h + 2) := by
    have s1 := ReachesO.of_step_eq (R_odd_cm1_hp1 hh)
    have s2 := ReachesO.of_step_eq (R_odd_c0 h h (by omega) (by omega))
    have s3 := odd_TR_climb hh (h - 1) 1 (h + 1) le_rfl (by omega) (by omega) (by omega)
    rw [show 1 + (h - 1) = h by omega, show h + 1 + (h - 1) = 2 * h by omega] at s3
    exact ((s1.trans s2).trans s3).trans r_h_m1
  by_cases hct : c = 2 * h
  · subst c
    by_cases hbh : b = h
    · subst b; exact ⟨h + 2, by omega, r_h_m1⟩
    by_cases hbp1 : b = h + 1
    · subst b; exact ⟨h + 2, by omega, r_hp1_m1⟩
    · exact ⟨2 * h + 2 - b, by omega, ReachesO.of_step_eq (R_odd_cm1_H hh b (by omega))⟩
  by_cases hbh : b = h
  · subst b
    by_cases hch : c = h
    · subst c; exact ⟨h + 3, by omega, odd_hh_to_0h3 hh⟩
    by_cases hcm3 : c = 2 * h - 2
    · subst c; exact ⟨h + 3, by omega, ReachesO.of_step_eq (R_odd_BR_h_m3 hh)⟩
    by_cases hcm2 : c = 2 * h - 1
    · subst c; exact ⟨h + 2, by omega, (ReachesO.of_step_eq (R_odd_BR_h_m2 hh)).trans r_hp1_m1⟩
    · have s1 := ReachesO.of_step_eq (R_odd_BR_h_int hh c (by omega) (by omega))
      rcases odd_wedge_to_Lambda hh (c + 3) (h + 2) (by omega) (by omega) (by omega) (by omega) with ⟨c', hc', s2⟩
      exact ⟨c', hc', s1.trans s2⟩
  by_cases hbp1 : b = h + 1
  · subst b
    by_cases hch : c = h
    · subst c; exact odd_D1_all_to_Lambda hh (h + 1) le_rfl (by omega)
    by_cases hcp1 : c = h + 1
    · subst c; exact odd_D0_all_to_Lambda hh (h + 1) (by omega) (by omega)
    by_cases hcm2 : c = 2 * h - 1
    · subst c; exact ⟨h + 2, by omega, ReachesO.of_step_eq (R_odd_BR_hp1_m2 hh)⟩
    · have s1 := ReachesO.of_step_eq (R_odd_BR_hp1_int hh c (by omega) (by omega))
      rcases odd_wedge_to_Lambda hh (c + 2) (h + 1) (by omega) (by omega) (by omega) (by omega) with ⟨c', hc', s2⟩
      exact ⟨c', hc', s1.trans s2⟩
  by_cases hcb : c ≤ b
  · exact odd_wedge_to_Lambda hh b c (by omega) hbm (by omega) hcb
  · have s1 := ReachesO.of_step_eq (R_odd_BR_ge hh b c (by omega) (by omega) (by omega) (by omega))
    rcases odd_wedge_to_Lambda hh (c + 1) (2 * h + 2 - b) (by omega) (by omega) (by omega) (by omega) with ⟨c', hc', s2⟩
    exact ⟨c', hc', s1.trans s2⟩

theorem odd_TL_to_Lambda {h : ℕ} (hh : 4 ≤ h) (b c : ℕ)
    (hb0 : 1 ≤ b) (hbh : b < h) (hc0 : 1 ≤ c) (hch : c < h) :
    ∃ c' < 2 * h + 1, ReachesO h (b, c) (0, c') := by
  by_cases hb1 : b = 1
  · subst b
    by_cases hc2 : c ≤ 2
    · have s1 := ReachesO.of_step_eq (R_odd_TL_1le2 hh c hc0 hc2)
      rcases odd_BR_to_Lambda hh (2 * h) (2 * h + 1 - c) (by omega) (by omega) (by omega) (by omega) with ⟨c', hc', s2⟩
      exact ⟨c', hc', s1.trans s2⟩
    · exact ⟨2 * h + 3 - c, by omega, ReachesO.of_step_eq (R_odd_TL_1ge3 hh c (by omega) hch)⟩
  by_cases hcb : c ≤ b + 1
  · have s1 := ReachesO.of_step_eq (R_odd_TL_le hh b c (by omega) hbh hc0 hch hcb)
    rcases odd_BR_to_Lambda hh (2 * h + 1 - b) (2 * h + 1 - c) (by omega) (by omega) (by omega) (by omega) with ⟨c', hc', s2⟩
    exact ⟨c', hc', s1.trans s2⟩
  · have s1 := ReachesO.of_step_eq (R_odd_TL_gt hh b c (by omega) hbh (by omega) hch)
    rcases odd_BR_to_Lambda hh (2 * h + 2 - b) (2 * h + 2 - c) (by omega) (by omega) (by omega) (by omega) with ⟨c', hc', s2⟩
    exact ⟨c', hc', s1.trans s2⟩

theorem odd_TR_low_to_Lambda {h : ℕ} (hh : 4 ≤ h) (b c : ℕ)
    (hb0 : 1 ≤ b) (hbh : b < h) (hc0 : h ≤ c) (hcl : c ≤ h + b) :
    ∃ c' < 2 * h + 1, ReachesO h (b, c) (0, c') := by
  have s1 := odd_TR_climb hh (h - b) b c hb0 (by omega) hc0 (by omega)
  rw [show b + (h - b) = h by omega] at s1
  rcases odd_BR_to_Lambda hh h (c + (h - b)) le_rfl (by omega) (by omega) (by omega) with ⟨c', hc', s2⟩
  exact ⟨c', hc', s1.trans s2⟩

theorem odd_c0_low_to_Lambda {h : ℕ} (hh : 4 ≤ h) (b : ℕ) (hb0 : 1 ≤ b) (hbh : b < h) :
    ∃ c' < 2 * h + 1, ReachesO h (b, 0) (0, c') := by
  have s1 := ReachesO.of_step_eq (R_odd_c0 h b hb0 (by omega))
  by_cases hbm : b + 1 < h
  · rcases odd_TL_to_Lambda hh 1 (b + 1) le_rfl (by omega) (by omega) hbm with ⟨c', hc', s2⟩
    exact ⟨c', hc', s1.trans s2⟩
  · have hbe : b + 1 = h := by omega
    rw [hbe] at s1
    rcases odd_TR_low_to_Lambda hh 1 h le_rfl (by omega) le_rfl (by omega) with ⟨c', hc', s2⟩
    exact ⟨c', hc', s1.trans s2⟩

theorem odd_TR_to_Lambda {h : ℕ} (hh : 4 ≤ h) (b c : ℕ)
    (hb0 : 1 ≤ b) (hbh : b < h) (hc0 : h ≤ c) (hcm : c < 2 * h + 1) :
    ∃ c' < 2 * h + 1, ReachesO h (b, c) (0, c') := by
  by_cases hcl : c ≤ h + b
  · exact odd_TR_low_to_Lambda hh b c hb0 hbh hc0 hcl
  · have s1 := odd_TR_climb hh (2 * h - c) b c hb0 (by omega) hc0 (by omega)
    rw [show c + (2 * h - c) = 2 * h by omega] at s1
    have s2 := ReachesO.of_step_eq (R_odd_cm1_L hh (b + (2 * h - c)) (by omega) (by omega))
    rcases odd_c0_low_to_Lambda hh (b + (2 * h - c)) (by omega) (by omega) with ⟨c', hc', s3⟩
    exact ⟨c', hc', (s1.trans s2).trans s3⟩

theorem odd_c0_to_Lambda {h : ℕ} (hh : 4 ≤ h) (b : ℕ) (hb0 : 1 ≤ b) (hbm : b < 2 * h + 1) :
    ∃ c' < 2 * h + 1, ReachesO h (b, 0) (0, c') := by
  by_cases hbh : b < h
  · exact odd_c0_low_to_Lambda hh b hb0 hbh
  by_cases hbt : b = 2 * h
  · subst b; exact ⟨0, by omega, ReachesO.of_step_eq (R_odd_c0_top hh)⟩
  · have s1 := ReachesO.of_step_eq (R_odd_c0 h b hb0 (by omega))
    rcases odd_TR_to_Lambda hh 1 (b + 1) le_rfl (by omega) (by omega) (by omega) with ⟨c', hc', s2⟩
    exact ⟨c', hc', s1.trans s2⟩

theorem odd_BL_h_to_Lambda {h : ℕ} (hh : 4 ≤ h) (c : ℕ) (hc0 : 1 ≤ c) (hch : c < h) :
    ∃ c' < 2 * h + 1, ReachesO h (h, c) (0, c') := by
  have s1 := ReachesO.of_step_eq (R_odd_BL_h hh c hc0 hch)
  rcases odd_BR_to_Lambda hh (h + 1) (2 * h - 1 - c) (by omega) (by omega) (by omega) (by omega) with ⟨c', hc', s2⟩
  exact ⟨c', hc', s1.trans s2⟩

theorem odd_BL_gt_to_Lambda {h : ℕ} (hh : 4 ≤ h) (b c : ℕ)
    (hb0 : h < b) (hbm : b < 2 * h + 1) (hc0 : 1 ≤ c) (hch : c < h) (hsum : 2 * h < b + c) :
    ∃ c' < 2 * h + 1, ReachesO h (b, c) (0, c') := by
  have s1 := ReachesO.of_step_eq (R_odd_BL_gt hh b c hb0 hc0 hch hsum)
  by_cases hcm1 : c = h - 1
  · subst c
    rw [show h - 1 + 1 = h by omega] at s1
    by_cases hb2 : b = h + 2
    · subst b
      rw [show 2 * h + 2 - (h + 2) = h by omega] at s1
      exact ⟨h + 3, by omega, s1.trans (odd_hh_to_0h3 hh)⟩
    · rcases odd_BL_h_to_Lambda hh (2 * h + 2 - b) (by omega) (by omega) with ⟨c', hc', s2⟩
      exact ⟨c', hc', s1.trans s2⟩
  · rcases odd_TL_to_Lambda hh (c + 1) (2 * h + 2 - b) (by omega) (by omega) (by omega) (by omega) with ⟨c', hc', s2⟩
    exact ⟨c', hc', s1.trans s2⟩

theorem odd_all_to_Lambda {h : ℕ} (hh : 4 ≤ h) (b c : ℕ) (hb : b < 2 * h + 1) (hc : c < 2 * h + 1) :
    ∃ c' < 2 * h + 1, ReachesO h (b, c) (0, c') := by
  by_cases hb0 : b = 0
  · subst b; exact ⟨c, hc, ReachesO.refl _⟩
  by_cases hc0 : c = 0
  · subst c; exact odd_c0_to_Lambda hh b (by omega) hb
  by_cases hbh : b < h
  · by_cases hch : c < h
    · exact odd_TL_to_Lambda hh b c (by omega) hbh (by omega) hch
    · exact odd_TR_to_Lambda hh b c (by omega) hbh (by omega) hc
  · by_cases hch : c < h
    · by_cases hbe : b = h
      · subst b; exact odd_BL_h_to_Lambda hh c (by omega) hch
      by_cases hsum : b + c = 2 * h
      · have s1 := ReachesO.of_step_eq (R_odd_BL_diag hh b c (by omega) (by omega) hch hsum)
        rcases odd_BL_gt_to_Lambda hh (b + 1) c (by omega) (by omega) (by omega) hch (by omega) with ⟨c', hc', s2⟩
        exact ⟨c', hc', s1.trans s2⟩
      by_cases hslt : b + c < 2 * h
      · have s1 := ReachesO.of_step_eq (R_odd_BL_lt hh b c (by omega) (by omega) hch hslt)
        by_cases hbp1 : b = h + 1
        · subst b
          rw [show 2 * h + 1 - (h + 1) = h by omega] at s1
          rcases odd_TR_to_Lambda hh (c + 1) h (by omega) (by omega) le_rfl (by omega) with ⟨c', hc', s2⟩
          exact ⟨c', hc', s1.trans s2⟩
        · rcases odd_TL_to_Lambda hh (c + 1) (2 * h + 1 - b) (by omega) (by omega) (by omega) (by omega) with ⟨c', hc', s2⟩
          exact ⟨c', hc', s1.trans s2⟩
      · exact odd_BL_gt_to_Lambda hh b c (by omega) hb (by omega) hch (by omega)
    · exact odd_BR_to_Lambda hh b c (by omega) hb (by omega) hc

/-! #### 1D Cycle on `Λ = {(0, c)}` for `m = 2 * h + 1` (`h ≥ 4`) -/

theorem odd_0_low_step {h c : ℕ} (hh : 4 ≤ h) (hc0 : 2 ≤ c) (hch : c < h) :
    ReachesO h (0, c) (0, c + 1) := by
  have s1 := ReachesO.of_step_eq (R_odd_b0_L h c (by omega) (by omega))
  have s2 := ReachesO.of_step_eq (R_odd_TL_le hh c 1 hc0 hch le_rfl (by omega) (by omega))
  rw [show 2 * h + 1 - 1 = 2 * h by omega] at s2
  have s3 := ReachesO.of_step_eq (R_odd_cm1_H hh (2 * h + 1 - c) (by omega))
  rw [show 2 * h + 2 - (2 * h + 1 - c) = c + 1 by omega] at s3
  exact (s1.trans s2).trans s3

theorem odd_0_low_climb {h : ℕ} (hh : 4 ≤ h) :
    ∀ k c : ℕ, 2 ≤ c → c + k ≤ h → ReachesO h (0, c) (0, c + k) := by
  intro k
  induction k with
  | zero => intro c _ _; exact ReachesO.refl _
  | succ k ih =>
    intro c hc0 hck
    have s1 := odd_0_low_step hh hc0 (by omega)
    have s2 := ih (c + 1) (by omega) (by omega)
    rw [show c + 1 + k = c + (k + 1) by omega] at s2
    exact s1.trans s2

theorem odd_0_hp1_to_hp2 {h : ℕ} (hh : 4 ≤ h) : ReachesO h (0, h + 1) (0, h + 2) := by
  have s1 := ReachesO.of_step_eq (R_odd_b0_H h (h + 1) (by omega))
  have s2 := ReachesO.of_step_eq (R_odd_c0 h (h + 1) (by omega) (by omega))
  have s3 := odd_TR_climb hh (h - 2) 1 (h + 2) le_rfl (by omega) (by omega) (by omega)
  rw [show 1 + (h - 2) = h - 1 by omega, show h + 2 + (h - 2) = 2 * h by omega] at s3
  have s4 := ReachesO.of_step_eq (R_odd_cm1_L hh (h - 1) (by omega) (by omega))
  have s5 := ReachesO.of_step_eq (R_odd_c0 h (h - 1) (by omega) (by omega))
  rw [show h - 1 + 1 = h by omega] at s5
  have s6 := odd_TR_climb hh (h - 1) 1 h le_rfl (by omega) le_rfl (by omega)
  rw [show 1 + (h - 1) = h by omega, show h + (h - 1) = 2 * h - 1 by omega] at s6
  have s7 := ReachesO.of_step_eq (R_odd_BR_h_m2 hh)
  have s8 := ReachesO.of_step_eq (R_odd_cm1_hp1 hh)
  have s9 := ReachesO.of_step_eq (R_odd_c0 h h (by omega) (by omega))
  have s10 := odd_TR_climb hh (h - 1) 1 (h + 1) le_rfl (by omega) (by omega) (by omega)
  rw [show 1 + (h - 1) = h by omega, show h + 1 + (h - 1) = 2 * h by omega] at s10
  have s11 := ReachesO.of_step_eq (R_odd_cm1_h hh)
  have s12 := ReachesO.of_step_eq (R_odd_BR_hp1_m2 hh)
  exact ((((((((((s1.trans s2).trans s3).trans s4).trans s5).trans s6).trans s7).trans s8).trans s9).trans s10).trans s11).trans s12

theorem odd_0_high_step2 {h c : ℕ} (hh : 4 ≤ h) (hc0 : h + 2 ≤ c) (hc1 : c ≤ 2 * h - 2) :
    ReachesO h (0, c) (0, c + 2) := by
  have s1 := ReachesO.of_step_eq (R_odd_b0_H h c (by omega))
  have s2 := ReachesO.of_step_eq (R_odd_c0 h c (by omega) (by omega))
  have s3 := odd_TR_climb hh (2 * h - 1 - c) 1 (c + 1) le_rfl (by omega) (by omega) (by omega)
  rw [show 1 + (2 * h - 1 - c) = 2 * h - c by omega,
    show c + 1 + (2 * h - 1 - c) = 2 * h by omega] at s3
  have s4 := ReachesO.of_step_eq (R_odd_cm1_L hh (2 * h - c) (by omega) (by omega))
  have s5 := ReachesO.of_step_eq (R_odd_c0 h (2 * h - c) (by omega) (by omega))
  rw [show 2 * h - c + 1 = 2 * h + 1 - c by omega] at s5
  have s6 := ReachesO.of_step_eq (R_odd_TL_1ge3 hh (2 * h + 1 - c) (by omega) (by omega))
  rw [show 2 * h + 3 - (2 * h + 1 - c) = c + 2 by omega] at s6
  exact ((((s1.trans s2).trans s3).trans s4).trans s5).trans s6

theorem odd_0_high_climb2 {h : ℕ} (hh : 4 ≤ h) :
    ∀ k c : ℕ, h + 2 ≤ c → c + 2 * k < 2 * h + 1 → ReachesO h (0, c) (0, c + 2 * k) := by
  intro k
  induction k with
  | zero => intro c _ _; simpa using ReachesO.refl _
  | succ k ih =>
    intro c hc0 hck
    have s1 := odd_0_high_step2 hh hc0 (by omega)
    have s2 := ih (c + 2) (by omega) (by omega)
    rw [show c + 2 + 2 * k = c + 2 * (k + 1) by omega] at s2
    exact s1.trans s2

theorem odd_0h_to_top {h : ℕ} (hh : 4 ≤ h) : ReachesO h (0, h) (2 * h, h + 1) := by
  have s1 := ReachesO.of_step_eq (R_odd_b0_L h h (by omega) le_rfl)
  have s2 := ReachesO.of_step_eq (R_odd_BL_h hh 1 le_rfl (by omega))
  rw [show 2 * h - 1 - 1 = 2 * h - 2 by omega] at s2
  have s3 := ReachesO.of_step_eq (R_odd_BR_hp1_int hh (2 * h - 2) (by omega) (by omega))
  rw [show 2 * h - 2 + 2 = 2 * h by omega] at s3
  exact (s1.trans s2).trans s3

theorem odd_0m2_to_top {h : ℕ} (hh : 4 ≤ h) : ReachesO h (0, 2 * h - 1) (2 * h, 2 * h - 1) := by
  have s1 := ReachesO.of_step_eq (R_odd_b0_H h (2 * h - 1) (by omega))
  have s2 := ReachesO.of_step_eq (R_odd_c0 h (2 * h - 1) (by omega) (by omega))
  rw [show 2 * h - 1 + 1 = 2 * h by omega] at s2
  have s3 := ReachesO.of_step_eq (R_odd_cm1_L hh 1 le_rfl (by omega))
  have s4 := ReachesO.of_step_eq (R_odd_c0 h 1 le_rfl (by omega))
  have s5 := ReachesO.of_step_eq (R_odd_TL_1le2 hh 2 (by omega) le_rfl)
  rw [show 2 * h + 1 - 2 = 2 * h - 1 by omega] at s5
  exact (((s1.trans s2).trans s3).trans s4).trans s5

theorem odd_00_to_all_0c {h : ℕ} (hh : 4 ≤ h) (c : ℕ) (hc : c < 2 * h + 1) :
    ReachesO h (0, 0) (0, c) := by
  have r01 : ReachesO h (0, 0) (0, 1) := ReachesO.of_step_eq R_odd_b0_c0
  have r12 : ReachesO h (0, 1) (0, 2) := by
    have s1 := ReachesO.of_step_eq (R_odd_b0_L h 1 le_rfl (by omega))
    have s2 := ReachesO.of_step_eq (R_odd_TL_1le2 hh 1 le_rfl (by omega))
    rw [show 2 * h + 1 - 1 = 2 * h by omega] at s2
    have s3 := ReachesO.of_step_eq (R_odd_cm1_H hh (2 * h) (by omega))
    rw [show 2 * h + 2 - 2 * h = 2 by omega] at s3
    exact (s1.trans s2).trans s3
  have r02 : ReachesO h (0, 0) (0, 2) := r01.trans r12
  by_cases hc0 : c = 0
  · subst c; exact ReachesO.refl _
  by_cases hc1 : c = 1
  · subst c; exact r01
  by_cases hch : c ≤ h
  · have s := odd_0_low_climb hh (c - 2) 2 le_rfl (by omega)
    rw [show 2 + (c - 2) = c by omega] at s
    exact r02.trans s
  have r0h : ReachesO h (0, 0) (0, h) := by
    have s := odd_0_low_climb hh (h - 2) 2 le_rfl (by omega)
    rw [show 2 + (h - 2) = h by omega] at s
    exact r02.trans s
  by_cases heven : h % 2 = 0
  · -- h even: (0, h) -> (0, h+3) ->+2 (0, 2h-1) -> (0, h+1) -> (0, h+2) ->+2 (0, 2h)
    have rh_h3 : ReachesO h (0, h) (0, h + 3) := by
      have s1 := odd_0h_to_top hh
      have s2 := odd_spine_climb_high hh (r := 2 * h) (by omega) (by omega)
        ((h - 4) / 2) (h + 1) le_rfl (by omega)
      rw [show h + 1 + 2 * ((h - 4) / 2) = 2 * h - 3 by omega] at s2
      have s3 := odd_spine_exit_r3 hh (r := 2 * h) (by omega) (by omega)
      have s4 := odd_D1_odd_to_hh hh (2 * h - 1) (by omega) (by omega) (by omega)
      rw [show 2 * h - 1 - 1 = 2 * h - 2 by omega] at s4
      exact (((s1.trans s2).trans s3).trans s4).trans (odd_hh_to_0h3 hh)
    have r0_h3 : ReachesO h (0, 0) (0, h + 3) := r0h.trans rh_h3
    have r0_hp1 : ReachesO h (0, 0) (0, h + 1) := by
      have s1 := odd_0_high_climb2 hh ((h - 4) / 2) (h + 3) (by omega) (by omega)
      rw [show h + 3 + 2 * ((h - 4) / 2) = 2 * h - 1 by omega] at s1
      exact ((r0_h3.trans s1).trans (odd_0m2_to_top hh)).trans (odd_D1_top_even hh heven)
    by_cases hcp1 : c = h + 1
    · subst c; exact r0_hp1
    by_cases hpar : (c - h) % 2 = 1
    · have s := odd_0_high_climb2 hh ((c - (h + 3)) / 2) (h + 3) (by omega) (by omega)
      rw [show h + 3 + 2 * ((c - (h + 3)) / 2) = c by omega] at s
      exact r0_h3.trans s
    · have s := odd_0_high_climb2 hh ((c - (h + 2)) / 2) (h + 2) le_rfl (by omega)
      rw [show h + 2 + 2 * ((c - (h + 2)) / 2) = c by omega] at s
      exact (r0_hp1.trans (odd_0_hp1_to_hp2 hh)).trans s
  · -- h odd: (0, h) -> (0, h+1) -> (0, h+2) ->+2 (0, 2h-1) -> (0, h+3) ->+2 (0, 2h)
    have hodd : h % 2 = 1 := by omega
    have rh_hp1 : ReachesO h (0, h) (0, h + 1) := by
      have s1 := odd_0h_to_top hh
      have s2 := odd_spine_climb_high hh (r := 2 * h) (by omega) (by omega)
        ((h - 3) / 2) (h + 1) le_rfl (by omega)
      rw [show h + 1 + 2 * ((h - 3) / 2) = 2 * h - 2 by omega] at s2
      have s3 := odd_spine_exit_r2 hh (r := 2 * h) (by omega) (by omega)
      exact ((s1.trans s2).trans s3).trans (odd_D0_m2_odd hh hodd)
    have r0_hp1 : ReachesO h (0, 0) (0, h + 1) := r0h.trans rh_hp1
    have r0_hp2 : ReachesO h (0, 0) (0, h + 2) := r0_hp1.trans (odd_0_hp1_to_hp2 hh)
    by_cases hcp1 : c = h + 1
    · subst c; exact r0_hp1
    by_cases hpar : (c - h) % 2 = 0
    · have s := odd_0_high_climb2 hh ((c - (h + 2)) / 2) (h + 2) le_rfl (by omega)
      rw [show h + 2 + 2 * ((c - (h + 2)) / 2) = c by omega] at s
      exact r0_hp2.trans s
    · have s1 := odd_0_high_climb2 hh ((h - 3) / 2) (h + 2) le_rfl (by omega)
      rw [show h + 2 + 2 * ((h - 3) / 2) = 2 * h - 1 by omega] at s1
      have s2 := odd_D1_odd_to_hh hh (2 * h) (by omega) (by omega) (by omega)
      have r0_h3 : ReachesO h (0, 0) (0, h + 3) :=
        (((r0_hp2.trans s1).trans (odd_0m2_to_top hh)).trans s2).trans (odd_hh_to_0h3 hh)
      have s := odd_0_high_climb2 hh ((c - (h + 3)) / 2) (h + 3) (by omega) (by omega)
      rw [show h + 3 + 2 * ((c - (h + 3)) / 2) = c by omega] at s
      exact r0_h3.trans s

theorem main_odd {h : ℕ} (hh : 4 ≤ h) (x : State (2 * h + 1)) :
    Reaches (2 * h + 1) (0, 0, 0) x := by
  refine reaches_all_of_sections (m := 2 * h + 1) (by omega) (reaches_a0 (by omega)) ?_ ?_ x
  · intro b c hb hc
    rcases odd_all_to_Lambda hh b c hb hc with ⟨c', hc', hr⟩
    exact ⟨c', hc', reaches_of_reachesO hh hb hc hr⟩
  · intro c hc
    exact reaches_of_reachesO hh (by omega) (by omega) (odd_00_to_all_0c hh c hc)

end MO510810Proof

/-! ### Section 6: Final Theorem (`OMA.solution`) -/

theorem OMA.solution : type_of% @OMA.S_mo_510810.main := by
  intro m hm x
  by_cases h1 : m = 1
  · subst m; exact MO510810Proof.main_m1 x
  by_cases h2 : m = 2
  · subst m; exact MO510810Proof.main_m2 x
  by_cases h3 : m = 3
  · subst m; exact MO510810Proof.main_m3 x
  by_cases h4 : m = 4
  · subst m; exact MO510810Proof.main_m4 x
  by_cases h5 : m = 5
  · subst m; exact MO510810Proof.main_m5 x
  by_cases h7 : m = 7
  · subst m; exact MO510810Proof.main_m7 x
  by_cases heven : m % 2 = 0
  · have hmeq : m = 2 * (m / 2) := by omega
    have hh : 3 ≤ m / 2 := by omega
    revert x
    rw [hmeq]
    exact MO510810Proof.main_even hh
  · have hmeq : m = 2 * (m / 2) + 1 := by omega
    have hh : 4 ≤ m / 2 := by omega
    revert x
    rw [hmeq]
    exact MO510810Proof.main_odd hh
