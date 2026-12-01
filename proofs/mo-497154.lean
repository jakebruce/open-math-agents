import OMAStatements.S_mo_497154

/-!
# Proof of MathOverflow 497154

We prove that the natural density of integers `n ≥ 2` whose powerful part `pp n`
has strictly fewer distinct prime factors than its squarefree part `sqf n` equals `1`.

The proof combines two elementary bounds over `n ∈ [1, x]`:
1. **Markov bound on `ω(pp n)`:** Each prime factor `p` of `pp n` satisfies `p^2 ∣ n`, so
   `∑_{n=1}^x ω(pp n) ≤ ∑_{d=2}^x ⌊x / d^2⌋ ≤ x ∑_{d=2}^x 1 / d^2 ≤ x`, giving
   `#{n ≤ x : ω(pp n) ≥ M} ≤ x / M`.
2. **Turán-Chebyshev second-moment bound on a fixed finite prime set `P`:** Since
   `∑_{p prime} 1 / p` diverges (`Nat.Primes.not_summable_one_div`), we choose a finite
   set `P` of primes with `S = ∑_{p ∈ P} 1 / p` arbitrarily large. Letting
   `f(n) = #{p ∈ P : p ∣ n} ≤ ω(n)`, exact divisor counting yields
   `∑_{n=1}^x (f(n) - S)^2 ≤ x S + 2 S |P|` for all `x`, so
   `#{n ≤ x : f(n) ≤ S / 2} ≤ 4 x / S + 8 |P| / S`.

Choosing `M` large and `S > max(4 M, 12 / ε)`, every `n ∈ [2, x]` outside both
exceptional sets satisfies `ω(pp n) < M` and `ω(n) ≥ f(n) > 2 M`, whence
`ω(sqf n) = ω(n) - ω(pp n) > M > ω(pp n)`.
-/

namespace OMA.P_mo_497154

open OMA.S_mo_497154
open scoped BigOperators

private lemma primeFactors_pp (n : ℕ) :
    (pp n).primeFactors = n.primeFactors.filter (fun p => 2 ≤ n.factorization p) := by
  unfold pp
  set S := n.primeFactors.filter (fun p => 2 ≤ n.factorization p)
  have hprod_ne : (∏ p ∈ S, p ^ n.factorization p) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    exact pow_ne_zero _ hprime.ne_zero
  ext q
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hq_prime, hq_dvd, _⟩
    rw [hq_prime.prime.dvd_finsetProd_iff] at hq_dvd
    rcases hq_dvd with ⟨p, hp, hq_dvd_pow⟩
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hq_dvd_p : q ∣ p := hq_prime.dvd_of_dvd_pow hq_dvd_pow
    have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq_prime hp_prime).mp hq_dvd_p
    rwa [hqp]
  · intro hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    have hq_ge : 2 ≤ n.factorization q := (Finset.mem_filter.mp hq).2
    refine ⟨hq_prime, ?_, hprod_ne⟩
    have hq_dvd_pow : q ∣ q ^ n.factorization q := dvd_pow_self q (by omega)
    exact hq_dvd_pow.trans (Finset.dvd_prod_of_mem (fun p => p ^ n.factorization p) hq)

private lemma primeFactors_sqf (n : ℕ) :
    (sqf n).primeFactors = n.primeFactors.filter (fun p => n.factorization p = 1) := by
  unfold sqf
  exact Nat.primeFactors_prod fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1

private lemma card_pp_add_card_sqf {n : ℕ} (hn : n ≠ 0) :
    (pp n).primeFactors.card + (sqf n).primeFactors.card = n.primeFactors.card := by
  rw [primeFactors_pp, primeFactors_sqf]
  have hdisj : Disjoint
      (n.primeFactors.filter (fun p => 2 ≤ n.factorization p))
      (n.primeFactors.filter (fun p => n.factorization p = 1)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    omega
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext p
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  · intro hp
    have hpos : 0 < n.factorization p := by
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
      exact hprime.factorization_pos_of_dvd hn hdvd
    by_cases h1 : n.factorization p = 1
    · exact Or.inr ⟨hp, h1⟩
    · exact Or.inl ⟨hp, by omega⟩

private lemma card_multiples_Icc (x d : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 x).filter (fun n => d ∣ n)).card = x / d := by
  have hcard : (Finset.Icc 1 (x / d)).card = x / d := by
    simp [Nat.card_Icc]
  rw [← hcard]
  symm
  refine Finset.card_bij (fun k _ => d * k) ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, dvd_mul_right d k⟩
    · exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hd.ne' (by omega))
    · exact (Nat.mul_le_mul_left d hk.2).trans (Nat.mul_div_le x d)
  · intro k₁ _ k₂ _ heq
    exact Nat.eq_of_mul_eq_mul_left hd heq
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn.2 with ⟨k, rfl⟩
    refine ⟨k, ?_, rfl⟩
    rw [Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · by_contra hk0
      have : k = 0 := by omega
      subst this
      simp at hn
    · exact (Nat.le_div_iff_mul_le hd).mpr (by linarith [hn.1.2])

private lemma sum_inv_sq_Icc_le_sub (x : ℕ) (hx : 1 ≤ x) :
    ∑ d ∈ Finset.Icc 2 x, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 - 1 / (x : ℝ) := by
  induction x, hx using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
      ext d
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc 2 k := by
      simp
    rw [hIcc, Finset.sum_insert hnotmem]
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
      push_cast
      rw [div_sub_div _ _ hkpos.ne' hk1pos.ne']
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

private lemma sum_inv_sq_Icc_le_one (x : ℕ) :
    ∑ d ∈ Finset.Icc 2 x, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · have h := sum_inv_sq_Icc_le_sub x hx
    have hpos : (0 : ℝ) ≤ 1 / (x : ℝ) := by positivity
    linarith

private lemma sum_card_pp_le (x : ℕ) :
    ∑ n ∈ Finset.Icc 1 x, ((pp n).primeFactors.card : ℝ) ≤ (x : ℝ) := by
  have hpoint : ∀ n ∈ Finset.Icc 1 x,
      (pp n).primeFactors.card ≤ ((Finset.Icc 2 x).filter (fun d => d ^ 2 ∣ n)).card := by
    intro n hn
    rw [primeFactors_pp]
    refine Finset.card_le_card ?_
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp.1
    have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp.1
    have hn_mem := Finset.mem_Icc.mp hn
    have hp_le_n : p ≤ n := Nat.le_of_dvd (by omega) hdvd
    refine ⟨Finset.mem_Icc.mpr ⟨hprime.two_le, hp_le_n.trans hn_mem.2⟩, ?_⟩
    exact (Nat.pow_dvd_pow p hp.2).trans (Nat.ordProj_dvd n p)
  have hnat : ∑ n ∈ Finset.Icc 1 x, (pp n).primeFactors.card ≤
      ∑ d ∈ Finset.Icc 2 x, x / d ^ 2 := by
    calc ∑ n ∈ Finset.Icc 1 x, (pp n).primeFactors.card
        ≤ ∑ n ∈ Finset.Icc 1 x, ((Finset.Icc 2 x).filter (fun d => d ^ 2 ∣ n)).card :=
          Finset.sum_le_sum hpoint
      _ = ∑ n ∈ Finset.Icc 1 x, ∑ d ∈ Finset.Icc 2 x, if d ^ 2 ∣ n then 1 else 0 := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.card_filter]
      _ = ∑ d ∈ Finset.Icc 2 x, ∑ n ∈ Finset.Icc 1 x, if d ^ 2 ∣ n then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ d ∈ Finset.Icc 2 x, ((Finset.Icc 1 x).filter (fun n => d ^ 2 ∣ n)).card := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.card_filter]
      _ = ∑ d ∈ Finset.Icc 2 x, x / d ^ 2 := by
          refine Finset.sum_congr rfl fun d hd => ?_
          have hd2 : 0 < d ^ 2 := by
            have := (Finset.mem_Icc.mp hd).1
            positivity
          exact card_multiples_Icc x (d ^ 2) hd2
  have hreal : ∑ n ∈ Finset.Icc 1 x, ((pp n).primeFactors.card : ℝ) ≤
      ∑ d ∈ Finset.Icc 2 x, ((x / d ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  calc ∑ n ∈ Finset.Icc 1 x, ((pp n).primeFactors.card : ℝ)
      ≤ ∑ d ∈ Finset.Icc 2 x, ((x / d ^ 2 : ℕ) : ℝ) := hreal
    _ ≤ ∑ d ∈ Finset.Icc 2 x, (x : ℝ) * ((1 : ℝ) / (d : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun d _ => ?_
        have hle : ((x / d ^ 2 : ℕ) : ℝ) ≤ (x : ℝ) / ((d ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
        push_cast at hle
        linarith [show (x : ℝ) * (1 / (d : ℝ) ^ 2) = (x : ℝ) / (d : ℝ) ^ 2 by ring]
    _ = (x : ℝ) * ∑ d ∈ Finset.Icc 2 x, (1 : ℝ) / (d : ℝ) ^ 2 := by
        rw [← Finset.mul_sum]
    _ ≤ (x : ℝ) * 1 := by
        exact mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le_one x) (Nat.cast_nonneg x)
    _ = (x : ℝ) := mul_one _

private lemma card_bad_pp_le (x M : ℕ) (hM : 0 < M) :
    (((Finset.Icc 1 x).filter (fun n => M ≤ (pp n).primeFactors.card)).card : ℝ) ≤
      (x : ℝ) / (M : ℝ) := by
  set B := (Finset.Icc 1 x).filter (fun n => M ≤ (pp n).primeFactors.card)
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [le_div_iff₀ hMpos]
  calc (B.card : ℝ) * (M : ℝ)
      = ∑ _n ∈ B, (M : ℝ) := by simp [mul_comm]
    _ ≤ ∑ n ∈ B, ((pp n).primeFactors.card : ℝ) := by
        refine Finset.sum_le_sum fun n hn => ?_
        exact_mod_cast (Finset.mem_filter.mp hn).2
    _ ≤ ∑ n ∈ Finset.Icc 1 x, ((pp n).primeFactors.card : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
        intro _ _ _
        exact Nat.cast_nonneg _
    _ ≤ (x : ℝ) := sum_card_pp_le x

private lemma exists_finset_primes_sum_inv_gt (B : ℝ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime) ∧ B < ∑ p ∈ P, (1 : ℝ) / (p : ℝ) := by
  by_contra h
  push Not at h
  have hsum : Summable (fun p : Nat.Primes => (1 / (p : ℕ) : ℝ)) := by
    refine summable_of_sum_le (c := B) (fun p => by positivity) ?_
    intro u
    let emb : Nat.Primes ↪ ℕ := ⟨fun p => (p : ℕ), Subtype.val_injective⟩
    let P : Finset ℕ := u.map emb
    have hP : ∀ p ∈ P, p.Prime := by
      intro p hp
      rcases Finset.mem_map.mp hp with ⟨q, _, rfl⟩
      exact q.prop
    have heq : ∑ p ∈ u, (1 / (p : ℕ) : ℝ) = ∑ p ∈ P, (1 : ℝ) / (p : ℝ) := by
      symm
      exact Finset.sum_map u emb (fun n : ℕ => (1 : ℝ) / (n : ℝ))
    rw [heq]
    exact h P hP
  exact Nat.Primes.not_summable_one_div hsum

private def f (P : Finset ℕ) (n : ℕ) : ℕ :=
  (P.filter (fun p => p ∣ n)).card

private noncomputable def S (P : Finset ℕ) : ℝ :=
  ∑ p ∈ P, (1 : ℝ) / (p : ℝ)

private lemma S_nonneg (P : Finset ℕ) : 0 ≤ S P :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma sum_f_ge (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (x : ℕ) :
    (x : ℝ) * S P - (P.card : ℝ) ≤ ∑ n ∈ Finset.Icc 1 x, (f P n : ℝ) := by
  have hnat : ∑ n ∈ Finset.Icc 1 x, f P n = ∑ p ∈ P, x / p := by
    calc ∑ n ∈ Finset.Icc 1 x, f P n
        = ∑ n ∈ Finset.Icc 1 x, ∑ p ∈ P, if p ∣ n then 1 else 0 := by
          refine Finset.sum_congr rfl fun n _ => ?_
          unfold f
          rw [Finset.card_filter]
      _ = ∑ p ∈ P, ∑ n ∈ Finset.Icc 1 x, if p ∣ n then 1 else 0 := Finset.sum_comm
      _ = ∑ p ∈ P, ((Finset.Icc 1 x).filter (fun n => p ∣ n)).card := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.card_filter]
      _ = ∑ p ∈ P, x / p := by
          refine Finset.sum_congr rfl fun p hp => ?_
          exact card_multiples_Icc x p (hP p hp).pos
  have hreal : ∑ n ∈ Finset.Icc 1 x, (f P n : ℝ) = ∑ p ∈ P, ((x / p : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rw [hreal]
  have hterm : ∀ p ∈ P, (x : ℝ) * ((1 : ℝ) / (p : ℝ)) - 1 ≤ ((x / p : ℕ) : ℝ) := by
    intro p hp
    have hppos_nat : 0 < p := (hP p hp).pos
    have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hppos_nat
    have hlt : x < p * (x / p + 1) := by
      have := Nat.lt_mul_div_succ x hppos_nat
      linarith
    have hltR : (x : ℝ) < (p : ℝ) * (((x / p : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
    have hdiv : (x : ℝ) / (p : ℝ) < ((x / p : ℕ) : ℝ) + 1 := (div_lt_iff₀ hppos).mpr (by linarith)
    linarith [show (x : ℝ) * ((1 : ℝ) / (p : ℝ)) = (x : ℝ) / (p : ℝ) by ring]
  calc (x : ℝ) * S P - (P.card : ℝ)
      = ∑ p ∈ P, ((x : ℝ) * ((1 : ℝ) / (p : ℝ)) - 1) := by
        unfold S
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ p ∈ P, ((x / p : ℕ) : ℝ) := Finset.sum_le_sum hterm

private lemma sum_f_sq_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (x : ℕ) :
    ∑ n ∈ Finset.Icc 1 x, ((f P n : ℝ) ^ 2) ≤ (x : ℝ) * S P + (x : ℝ) * (S P) ^ 2 := by
  have hexpand : ∀ n : ℕ, (f P n : ℝ) ^ 2 =
      (∑ p ∈ P, if p ∣ n then (1 : ℝ) else 0) +
      ∑ p ∈ P, ∑ q ∈ P.erase p, if p * q ∣ n then (1 : ℝ) else 0 := by
    intro n
    have hf : (f P n : ℝ) = ∑ p ∈ P, if p ∣ n then (1 : ℝ) else 0 := by
      unfold f
      rw [Finset.card_filter]
      push_cast
      rfl
    rw [hf, sq, Finset.sum_mul]
    have hsplit : ∀ p ∈ P,
        (if p ∣ n then (1 : ℝ) else 0) * (∑ q ∈ P, if q ∣ n then (1 : ℝ) else 0) =
        (if p ∣ n then (1 : ℝ) else 0) +
        ∑ q ∈ P.erase p, if p * q ∣ n then (1 : ℝ) else 0 := by
      intro p hp
      rw [← Finset.add_sum_erase _ _ hp, mul_add]
      congr 1
      · split_ifs <;> ring
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hq_mem : q ∈ P := Finset.mem_of_mem_erase hq
        have hqp : q ≠ p := Finset.ne_of_mem_erase hq
        have hcop : Nat.Coprime p q :=
          (Nat.coprime_primes (hP p hp) (hP q hq_mem)).mpr hqp.symm
        have hdvd_iff : p * q ∣ n ↔ p ∣ n ∧ q ∣ n :=
          ⟨fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
           fun h => hcop.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
        by_cases h1 : p ∣ n <;> by_cases h2 : q ∣ n
        · simp [h1, h2, hdvd_iff.mpr ⟨h1, h2⟩]
        · have hnot : ¬ (p * q ∣ n) := fun h => h2 (hdvd_iff.mp h).2
          simp [h1, h2, hnot]
        · have hnot : ¬ (p * q ∣ n) := fun h => h1 (hdvd_iff.mp h).1
          simp [h1, h2, hnot]
        · have hnot : ¬ (p * q ∣ n) := fun h => h1 (hdvd_iff.mp h).1
          simp [h1, h2, hnot]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hsum_eq : ∑ n ∈ Finset.Icc 1 x, ((f P n : ℝ) ^ 2) =
      (∑ p ∈ P, ((x / p : ℕ) : ℝ)) +
      ∑ p ∈ P, ∑ q ∈ P.erase p, ((x / (p * q) : ℕ) : ℝ) := by
    rw [Finset.sum_congr rfl (fun n _ => hexpand n), Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hcard := card_multiples_Icc x p (hP p hp).pos
      rw [← hcard, Finset.card_filter]
      push_cast
      rfl
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hq_mem : q ∈ P := Finset.mem_of_mem_erase hq
      have hcard := card_multiples_Icc x (p * q) (mul_pos (hP p hp).pos (hP q hq_mem).pos)
      rw [← hcard, Finset.card_filter]
      push_cast
      rfl
  rw [hsum_eq]
  have hdiag : ∑ p ∈ P, ((x / p : ℕ) : ℝ) ≤ (x : ℝ) * S P := by
    unfold S
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    have hle : ((x / p : ℕ) : ℝ) ≤ (x : ℝ) / (p : ℝ) := Nat.cast_div_le
    linarith [show (x : ℝ) * ((1 : ℝ) / (p : ℝ)) = (x : ℝ) / (p : ℝ) by ring]
  have hoff : ∑ p ∈ P, ∑ q ∈ P.erase p, ((x / (p * q) : ℕ) : ℝ) ≤ (x : ℝ) * (S P) ^ 2 := by
    calc ∑ p ∈ P, ∑ q ∈ P.erase p, ((x / (p * q) : ℕ) : ℝ)
        ≤ ∑ p ∈ P, ∑ q ∈ P.erase p, (x : ℝ) * ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (q : ℝ)) := by
          refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
          have hle : ((x / (p * q) : ℕ) : ℝ) ≤ (x : ℝ) / ((p * q : ℕ) : ℝ) := Nat.cast_div_le
          push_cast at hle
          linarith [show (x : ℝ) * (1 / (p : ℝ)) * (1 / (q : ℝ)) = (x : ℝ) / ((p : ℝ) * (q : ℝ)) by ring]
      _ ≤ ∑ p ∈ P, ∑ q ∈ P, (x : ℝ) * ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (q : ℝ)) := by
          refine Finset.sum_le_sum fun p _ => ?_
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset p P) ?_
          intro _ _ _
          positivity
      _ = (x : ℝ) * (S P) ^ 2 := by
          unfold S
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          ring
  linarith

private lemma sum_f_sub_S_sq_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (x : ℕ) :
    ∑ n ∈ Finset.Icc 1 x, ((f P n : ℝ) - S P) ^ 2 ≤ (x : ℝ) * S P + 2 * S P * (P.card : ℝ) := by
  have h1 := sum_f_ge P hP x
  have h2 := sum_f_sq_le P hP x
  have hS : 0 ≤ S P := S_nonneg P
  have hexp : ∑ n ∈ Finset.Icc 1 x, ((f P n : ℝ) - S P) ^ 2 =
      (∑ n ∈ Finset.Icc 1 x, (f P n : ℝ) ^ 2) -
      2 * S P * (∑ n ∈ Finset.Icc 1 x, (f P n : ℝ)) +
      (x : ℝ) * (S P) ^ 2 := by
    have hcard : ((Finset.Icc 1 x).card : ℝ) = (x : ℝ) := by
      rw [Nat.card_Icc]
      have : x + 1 - 1 = x := by omega
      rw [this]
    have hsub : ∀ n : ℕ, ((f P n : ℝ) - S P) ^ 2 =
        (f P n : ℝ) ^ 2 - 2 * S P * (f P n : ℝ) + (S P) ^ 2 := fun n => by ring
    simp_rw [hsub]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul, hcard]
  rw [hexp]
  nlinarith

private lemma card_bad_f_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hS : 0 < S P) (x : ℕ) :
    (((Finset.Icc 1 x).filter (fun n => (f P n : ℝ) ≤ S P / 2)).card : ℝ) ≤
      4 * (x : ℝ) / S P + 8 * (P.card : ℝ) / S P := by
  set B := (Finset.Icc 1 x).filter (fun n => (f P n : ℝ) ≤ S P / 2)
  have hvar : ((S P) ^ 2 / 4) * (B.card : ℝ) ≤ (x : ℝ) * S P + 2 * S P * (P.card : ℝ) := by
    calc ((S P) ^ 2 / 4) * (B.card : ℝ)
        = ∑ _n ∈ B, (S P) ^ 2 / 4 := by simp [mul_comm]
      _ ≤ ∑ n ∈ B, ((f P n : ℝ) - S P) ^ 2 := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hle : (f P n : ℝ) ≤ S P / 2 := (Finset.mem_filter.mp hn).2
          nlinarith
      _ ≤ ∑ n ∈ Finset.Icc 1 x, ((f P n : ℝ) - S P) ^ 2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
          intro _ _ _
          exact sq_nonneg _
      _ ≤ (x : ℝ) * S P + 2 * S P * (P.card : ℝ) := sum_f_sub_S_sq_le P hP x
  have hpos : (0 : ℝ) < (S P) ^ 2 / 4 := by positivity
  have hdiv : (B.card : ℝ) ≤ ((x : ℝ) * S P + 2 * S P * (P.card : ℝ)) / ((S P) ^ 2 / 4) :=
    (le_div_iff₀ hpos).mpr (by linarith)
  have hsimp : ((x : ℝ) * S P + 2 * S P * (P.card : ℝ)) / ((S P) ^ 2 / 4) =
      4 * (x : ℝ) / S P + 8 * (P.card : ℝ) / S P := by
    field_simp [hS.ne']
    ring
  linarith

private lemma f_le_card_primeFactors (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {n : ℕ} (hn : n ≠ 0) : f P n ≤ n.primeFactors.card := by
  unfold f
  refine Finset.card_le_card ?_
  intro p hp
  rw [Finset.mem_filter] at hp
  exact Nat.mem_primeFactors.mpr ⟨hP p hp.1, hp.2, hn⟩

private theorem main_proved :
    Filter.Tendsto (fun x : ℕ => (cnt x : ℝ) / x) Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (3 / ε)
  have hM_pos : 0 < M := by
    have : (0 : ℝ) < (M : ℝ) := lt_trans (by positivity) hM_gt
    exact Nat.cast_pos.mp this
  have hM_inv : (1 : ℝ) / (M : ℝ) < ε / 3 := by
    have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    rw [div_lt_iff₀ hM_real]
    have h1 : 3 < (M : ℝ) * ε := (div_lt_iff₀ hε).mp hM_gt
    linarith
  obtain ⟨P, hP, hS_gt⟩ := exists_finset_primes_sum_inv_gt (max (4 * (M : ℝ)) (12 / ε))
  have hS_ge_M : 4 * (M : ℝ) < S P := lt_of_le_of_lt (le_max_left _ _) hS_gt
  have hS_ge_eps : 12 / ε < S P := lt_of_le_of_lt (le_max_right _ _) hS_gt
  have hS_pos : 0 < S P := lt_trans (by positivity) hS_ge_eps
  have hS_inv : 4 / S P < ε / 3 := by
    rw [div_lt_iff₀ hS_pos]
    have h1 : 12 < S P * ε := (div_lt_iff₀ hε).mp hS_ge_eps
    linarith
  set C : ℝ := 1 + 8 * (P.card : ℝ) / S P
  have hC_pos : 0 < C := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (3 * C / ε)
  refine ⟨max 2 N₀, fun x hx => ?_⟩
  have hx2 : 2 ≤ x := le_trans (le_max_left _ _) hx
  have hxN₀ : N₀ ≤ x := le_trans (le_max_right _ _) hx
  have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Upper bound: cnt x / x ≤ 1
  have hcnt_le : (cnt x : ℝ) / (x : ℝ) ≤ 1 := by
    rw [div_le_one hx_pos]
    have hle_nat : cnt x ≤ x := by
      unfold cnt
      calc ((Finset.Icc 2 x).filter _).card
          ≤ (Finset.Icc 2 x).card := Finset.card_filter_le _ _
        _ = x + 1 - 2 := Nat.card_Icc 2 x
        _ ≤ x := by omega
    exact_mod_cast hle_nat
  -- Lower bound via union bound over good ∪ bad1 ∪ bad2
  set good := (Finset.Icc 2 x).filter (fun n => (pp n).primeFactors.card < (sqf n).primeFactors.card)
  set bad₁ := (Finset.Icc 1 x).filter (fun n => (f P n : ℝ) ≤ S P / 2)
  set bad₂ := (Finset.Icc 1 x).filter (fun n => M ≤ (pp n).primeFactors.card)
  have hcover : Finset.Icc 2 x ⊆ good ∪ (bad₁ ∪ bad₂) := by
    intro n hn
    have hn_mem := Finset.mem_Icc.mp hn
    have hn_ne : n ≠ 0 := by omega
    have hn1 : n ∈ Finset.Icc 1 x := Finset.mem_Icc.mpr ⟨by omega, hn_mem.2⟩
    by_cases h1 : (f P n : ℝ) ≤ S P / 2
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn1, h1⟩))
    · by_cases h2 : M ≤ (pp n).primeFactors.card
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn1, h2⟩))
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, ?_⟩)
        have hf_gt_real : (2 * (M : ℝ)) < (f P n : ℝ) := by linarith
        have hf_gt : 2 * M < f P n := by exact_mod_cast hf_gt_real
        have hf_le : f P n ≤ n.primeFactors.card := f_le_card_primeFactors P hP hn_ne
        have hpart := card_pp_add_card_sqf hn_ne
        omega
  have hcard_nat : x - 1 ≤ cnt x + bad₁.card + bad₂.card := by
    have h1 : (Finset.Icc 2 x).card ≤ (good ∪ (bad₁ ∪ bad₂)).card := Finset.card_le_card hcover
    have h2 : (good ∪ (bad₁ ∪ bad₂)).card ≤ good.card + (bad₁ ∪ bad₂).card :=
      Finset.card_union_le _ _
    have h3 : (bad₁ ∪ bad₂).card ≤ bad₁.card + bad₂.card := Finset.card_union_le _ _
    have hIcc : (Finset.Icc 2 x).card = x - 1 := by
      rw [Nat.card_Icc]
      omega
    change x - 1 ≤ good.card + bad₁.card + bad₂.card
    omega
  have hcard_real : (x : ℝ) - 1 ≤ (cnt x : ℝ) + (bad₁.card : ℝ) + (bad₂.card : ℝ) := by
    have hcast : ((x - 1 : ℕ) : ℝ) ≤ (cnt x : ℝ) + (bad₁.card : ℝ) + (bad₂.card : ℝ) := by
      exact_mod_cast hcard_nat
    rw [Nat.cast_sub (by omega : 1 ≤ x), Nat.cast_one] at hcast
    exact hcast
  have hb1 : (bad₁.card : ℝ) ≤ 4 * (x : ℝ) / S P + 8 * (P.card : ℝ) / S P :=
    card_bad_f_le P hP hS_pos x
  have hb2 : (bad₂.card : ℝ) ≤ (x : ℝ) / (M : ℝ) := card_bad_pp_le x M hM_pos
  have hCx : C / (x : ℝ) < ε / 3 := by
    have hN₀_le_x : (N₀ : ℝ) ≤ (x : ℝ) := Nat.cast_le.mpr hxN₀
    have hgt : 3 * C / ε < (x : ℝ) := lt_of_lt_of_le hN₀ hN₀_le_x
    have hmul : 3 * C < (x : ℝ) * ε := (div_lt_iff₀ hε).mp hgt
    rw [div_lt_iff₀ hx_pos]
    linarith
  have hdiff : 1 - (cnt x : ℝ) / (x : ℝ) < ε := by
    have hnum : (x : ℝ) - (cnt x : ℝ) ≤
        (x : ℝ) / (M : ℝ) + 4 * (x : ℝ) / S P + C := by
      change (x : ℝ) - (cnt x : ℝ) ≤
          (x : ℝ) / (M : ℝ) + 4 * (x : ℝ) / S P + (1 + 8 * (P.card : ℝ) / S P)
      linarith
    have hdiv : ((x : ℝ) - (cnt x : ℝ)) / (x : ℝ) ≤
        1 / (M : ℝ) + 4 / S P + C / (x : ℝ) := by
      have hrhs : ((x : ℝ) / (M : ℝ) + 4 * (x : ℝ) / S P + C) / (x : ℝ) =
          1 / (M : ℝ) + 4 / S P + C / (x : ℝ) := by
        field_simp [hx_pos.ne']
      calc ((x : ℝ) - (cnt x : ℝ)) / (x : ℝ)
          ≤ ((x : ℝ) / (M : ℝ) + 4 * (x : ℝ) / S P + C) / (x : ℝ) :=
            div_le_div_of_nonneg_right hnum hx_pos.le
        _ = 1 / (M : ℝ) + 4 / S P + C / (x : ℝ) := hrhs
    have hlhs : ((x : ℝ) - (cnt x : ℝ)) / (x : ℝ) = 1 - (cnt x : ℝ) / (x : ℝ) := by
      rw [sub_div, div_self hx_pos.ne']
    linarith
  rw [Real.dist_eq, abs_of_nonpos (by linarith)]
  linarith

end OMA.P_mo_497154

theorem OMA.solution : type_of% @OMA.S_mo_497154.main := OMA.P_mo_497154.main_proved
