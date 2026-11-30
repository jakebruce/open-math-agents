import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R1_H2_R1_H1_R2

/-!
# Counting bad sixth-edge pairs (`Erdos101.erdos_101.R3.H2.R3.H2.R3.H3.R1.H2.R1.H1.R2.H1`)

We prove the elementary incidence bound for `V = T \ B` under `NonCollinearFor 5 (T : Set ℝ²)`:
1. Every line `line[ℝ, a, b]` contains at most `4` points of `T`.
2. Bad pairs `(y, z) ∈ V ×ˢ V` whose joining line hits some `a ∈ B` are covered by
   `(y, a) ∈ V × B` together with `z ∈ T ∩ line[ℝ, y, a]`, giving at most `4 * V.card * B.card`.
3. For any `u : ℝ²`, every `q ∈ V` with `u ∈ W q` lies on `line[ℝ, u, v]` for some `v ∈ B`,
   giving at most `4 * B.card` such `q`. Hence bad pairs `(y, z)` whose joining line carries
   distinct `p, q ∈ V` with `u ∈ W p ∩ W q` are covered by `(p, u, q, y, z)` with `|W p| = 4`
   and `y, z ∈ T ∩ line[ℝ, p, q]`, giving at most `256 * V.card * B.card`.
4. Combining both bounds yields `4 + 256 = 260` times `V.card * B.card`.
-/

namespace Erdos101R2H1Proof

open EuclideanGeometry Finset
open scoped BigOperators Classical

private lemma collinear_of_subset_line {a b : ℝ²} {S : Set ℝ²}
    (hS : S ⊆ (line[ℝ, a, b] : Set ℝ²)) : Collinear ℝ S := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b -ᵥ a, fun x hx => ?_⟩
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hS hx)
  exact ⟨r, hr.symm⟩

private lemma card_filter_line_le_four (T : Finset ℝ²)
    (hT : NonCollinearFor 5 (T : Set ℝ²)) (a b : ℝ²) :
    (T.filter (fun x => x ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hlt
  have hST : (S : Set ℝ²) ⊆ (T : Set ℝ²) := by
    intro x hx
    exact Finset.mem_coe.mpr (Finset.mem_filter.mp (hSsub (Finset.mem_coe.mp hx))).1
  have hSline : (S : Set ℝ²) ⊆ (line[ℝ, a, b] : Set ℝ²) := by
    intro x hx
    exact (Finset.mem_filter.mp (hSsub (Finset.mem_coe.mp hx))).2
  have hSncard : (S : Set ℝ²).ncard = 5 := by
    rw [Set.ncard_coe_finset, hScard]
  exact hT (S : Set ℝ²) hST S.finite_toSet hSncard (collinear_of_subset_line hSline)

private lemma line_eq_of_mem_of_mem {a b x y : ℝ²} (hxy : x ≠ y)
    (hx : x ∈ line[ℝ, a, b]) (hy : y ∈ line[ℝ, a, b]) :
    line[ℝ, x, y] = line[ℝ, a, b] :=
  affineSpan_pair_eq_of_mem_of_mem_of_ne hx hy hxy

private lemma card_witness_fiber_le (T B : Finset ℝ²) (W : ℝ² → Finset ℝ²)
    (hT : NonCollinearFor 5 (T : Set ℝ²))
    (hW : ∀ p ∈ T \ B, (W p).card = 4 ∧ ∃ a ∈ B, ∃ b ∈ B, ∃ c₁ ∈ B, ∃ d ∈ B,
      W p = {a, b, c₁, d} ∧ a ≠ b ∧ c₁ ≠ d ∧
      line[ℝ, a, b] ≠ line[ℝ, c₁, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c₁, d])
    (u : ℝ²) :
    ((T \ B).filter (fun q => u ∈ W q)).card ≤ 4 * B.card := by
  have hsub : (T \ B).filter (fun q => u ∈ W q) ⊆
      B.biUnion (fun v => T.filter (fun q => q ∈ line[ℝ, u, v])) := by
    intro q hq
    obtain ⟨hqV, huW⟩ := Finset.mem_filter.mp hq
    have hqT : q ∈ T := (Finset.mem_sdiff.mp hqV).1
    obtain ⟨_, a, ha, b, hb, c₁, hc₁, d, hd, hWeq, _, _, _, hqab, hqcd⟩ := hW q hqV
    rw [hWeq] at huW
    simp only [Finset.mem_insert, Finset.mem_singleton] at huW
    rw [Finset.mem_biUnion]
    rcases huW with rfl | rfl | rfl | rfl
    · exact ⟨b, hb, Finset.mem_filter.mpr ⟨hqT, hqab⟩⟩
    · refine ⟨a, ha, Finset.mem_filter.mpr ⟨hqT, ?_⟩⟩
      simpa only [Set.pair_comm] using hqab
    · exact ⟨d, hd, Finset.mem_filter.mpr ⟨hqT, hqcd⟩⟩
    · refine ⟨c₁, hc₁, Finset.mem_filter.mpr ⟨hqT, ?_⟩⟩
      simpa only [Set.pair_comm] using hqcd
  calc
    ((T \ B).filter (fun q => u ∈ W q)).card
      ≤ (B.biUnion (fun v => T.filter (fun q => q ∈ line[ℝ, u, v]))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ v ∈ B, (T.filter (fun q => q ∈ line[ℝ, u, v])).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ B, 4 :=
        Finset.sum_le_sum (fun v _ => card_filter_line_le_four T hT u v)
    _ = 4 * B.card := by
        simp [Finset.sum_const, mul_comm]

private lemma card_hitB_le (T B : Finset ℝ²)
    (hT : NonCollinearFor 5 (T : Set ℝ²)) :
    let V := T \ B
    ((V ×ˢ V).filter (fun yz => yz.1 ≠ yz.2 ∧ ∃ a ∈ B, a ∈ line[ℝ, yz.1, yz.2])).card ≤
      4 * V.card * B.card := by
  intro V
  let S₁ := (V ×ˢ V).filter (fun yz => yz.1 ≠ yz.2 ∧ ∃ a ∈ B, a ∈ line[ℝ, yz.1, yz.2])
  let U := V.biUnion (fun y =>
    B.biUnion (fun a => (T.filter (fun z => z ∈ line[ℝ, y, a])).image (fun z => (y, z))))
  have hsub : S₁ ⊆ U := by
    intro yz hyz
    obtain ⟨hyzV, _, a, haB, haL⟩ := Finset.mem_filter.mp hyz
    obtain ⟨hyV, hzV⟩ := Finset.mem_product.mp hyzV
    have hyNotB : yz.1 ∉ B := (Finset.mem_sdiff.mp hyV).2
    have hya : yz.1 ≠ a := fun h => hyNotB (h ▸ haB)
    have hline : line[ℝ, yz.1, a] = line[ℝ, yz.1, yz.2] :=
      line_eq_of_mem_of_mem hya (left_mem_affineSpan_pair ℝ yz.1 yz.2) haL
    have hzL : yz.2 ∈ line[ℝ, yz.1, a] := by
      rw [hline]
      exact right_mem_affineSpan_pair ℝ yz.1 yz.2
    have hzT : yz.2 ∈ T := (Finset.mem_sdiff.mp hzV).1
    refine Finset.mem_biUnion.mpr ⟨yz.1, hyV, Finset.mem_biUnion.mpr ⟨a, haB, ?_⟩⟩
    exact Finset.mem_image.mpr ⟨yz.2, Finset.mem_filter.mpr ⟨hzT, hzL⟩, by cases yz; rfl⟩
  calc
    S₁.card ≤ U.card := Finset.card_le_card hsub
    _ ≤ ∑ y ∈ V, (B.biUnion (fun a =>
          (T.filter (fun z => z ∈ line[ℝ, y, a])).image (fun z => (y, z)))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ y ∈ V, ∑ a ∈ B,
          ((T.filter (fun z => z ∈ line[ℝ, y, a])).image (fun z => (y, z))).card :=
        Finset.sum_le_sum (fun y _ => Finset.card_biUnion_le)
    _ ≤ ∑ y ∈ V, ∑ a ∈ B, 4 :=
        Finset.sum_le_sum (fun y _ => Finset.sum_le_sum (fun a _ =>
          Finset.card_image_le.trans (card_filter_line_le_four T hT y a)))
    _ = 4 * V.card * B.card := by
        simp [Finset.sum_const]
        ring

private lemma card_collision_le (T B : Finset ℝ²) (W : ℝ² → Finset ℝ²)
    (hT : NonCollinearFor 5 (T : Set ℝ²))
    (hW : ∀ p ∈ T \ B, (W p).card = 4 ∧ ∃ a ∈ B, ∃ b ∈ B, ∃ c₁ ∈ B, ∃ d ∈ B,
      W p = {a, b, c₁, d} ∧ a ≠ b ∧ c₁ ≠ d ∧
      line[ℝ, a, b] ≠ line[ℝ, c₁, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c₁, d]) :
    let V := T \ B
    ((V ×ˢ V).filter (fun yz => yz.1 ≠ yz.2 ∧
      ∃ p ∈ V, ∃ q ∈ V, p ≠ q ∧ p ∈ line[ℝ, yz.1, yz.2] ∧ q ∈ line[ℝ, yz.1, yz.2] ∧
        ¬ Disjoint (W p) (W q))).card ≤ 256 * V.card * B.card := by
  intro V
  let S₂ := (V ×ˢ V).filter (fun yz => yz.1 ≠ yz.2 ∧
    ∃ p ∈ V, ∃ q ∈ V, p ≠ q ∧ p ∈ line[ℝ, yz.1, yz.2] ∧ q ∈ line[ℝ, yz.1, yz.2] ∧
      ¬ Disjoint (W p) (W q))
  let Lset (p q : ℝ²) := T.filter (fun x => x ∈ line[ℝ, p, q])
  let U := V.biUnion (fun p =>
    (W p).biUnion (fun u =>
      (V.filter (fun q => u ∈ W q)).biUnion (fun q => Lset p q ×ˢ Lset p q)))
  have hsub : S₂ ⊆ U := by
    intro yz hyz
    obtain ⟨hyzV, _, p, hpV, q, hqV, hpq, hpL, hqL, hnd⟩ := Finset.mem_filter.mp hyz
    obtain ⟨hyV, hzV⟩ := Finset.mem_product.mp hyzV
    obtain ⟨u, huWp, huWq⟩ := Finset.not_disjoint_iff.mp hnd
    have hline : line[ℝ, p, q] = line[ℝ, yz.1, yz.2] :=
      line_eq_of_mem_of_mem hpq hpL hqL
    have hyT : yz.1 ∈ T := (Finset.mem_sdiff.mp hyV).1
    have hzT : yz.2 ∈ T := (Finset.mem_sdiff.mp hzV).1
    have hyL : yz.1 ∈ Lset p q := by
      refine Finset.mem_filter.mpr ⟨hyT, ?_⟩
      rw [hline]
      exact left_mem_affineSpan_pair ℝ yz.1 yz.2
    have hzL : yz.2 ∈ Lset p q := by
      refine Finset.mem_filter.mpr ⟨hzT, ?_⟩
      rw [hline]
      exact right_mem_affineSpan_pair ℝ yz.1 yz.2
    refine Finset.mem_biUnion.mpr ⟨p, hpV, Finset.mem_biUnion.mpr ⟨u, huWp, ?_⟩⟩
    refine Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨hqV, huWq⟩, ?_⟩
    exact Finset.mem_product.mpr ⟨hyL, hzL⟩
  have hinner : ∀ p q : ℝ², (Lset p q ×ˢ Lset p q).card ≤ 16 := by
    intro p q
    rw [Finset.card_product]
    have h4 : (Lset p q).card ≤ 4 := card_filter_line_le_four T hT p q
    exact Nat.mul_le_mul h4 h4
  calc
    S₂.card ≤ U.card := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ V, ((W p).biUnion (fun u =>
          (V.filter (fun q => u ∈ W q)).biUnion (fun q => Lset p q ×ˢ Lset p q))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ p ∈ V, ∑ u ∈ W p,
          ((V.filter (fun q => u ∈ W q)).biUnion (fun q => Lset p q ×ˢ Lset p q)).card :=
        Finset.sum_le_sum (fun p _ => Finset.card_biUnion_le)
    _ ≤ ∑ p ∈ V, ∑ u ∈ W p, ∑ q ∈ V.filter (fun q => u ∈ W q), (Lset p q ×ˢ Lset p q).card :=
        Finset.sum_le_sum (fun p _ => Finset.sum_le_sum (fun u _ => Finset.card_biUnion_le))
    _ ≤ ∑ p ∈ V, ∑ u ∈ W p, ∑ _q ∈ V.filter (fun q => u ∈ W q), 16 :=
        Finset.sum_le_sum (fun p _ => Finset.sum_le_sum (fun u _ =>
          Finset.sum_le_sum (fun q _ => hinner p q)))
    _ ≤ ∑ p ∈ V, ∑ _u ∈ W p, (64 * B.card) := by
        refine Finset.sum_le_sum (fun p _ => Finset.sum_le_sum (fun u _ => ?_))
        have hqle : (V.filter (fun q => u ∈ W q)).card ≤ 4 * B.card :=
          card_witness_fiber_le T B W hT hW u
        simp only [Finset.sum_const, smul_eq_mul]
        omega
    _ = ∑ p ∈ V, 256 * B.card := by
        refine Finset.sum_congr rfl (fun p hp => ?_)
        have hWp4 : (W p).card = 4 := (hW p hp).1
        simp only [Finset.sum_const, smul_eq_mul, hWp4]
        ring
    _ = 256 * V.card * B.card := by
        simp [Finset.sum_const]
        ring

theorem main_proof :
    OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R1_H2_R1_H1_R2.H1 := by
  intro T B W hT _hBT hW
  dsimp only
  have hsub :
      (((T \ B) ×ˢ (T \ B)).filter (fun yz => yz.1 ≠ yz.2 ∧
        ((∃ a ∈ B, a ∈ line[ℝ, yz.1, yz.2]) ∨
         (∃ p ∈ T \ B, ∃ q ∈ T \ B, p ≠ q ∧ p ∈ line[ℝ, yz.1, yz.2] ∧ q ∈ line[ℝ, yz.1, yz.2] ∧
           ¬ Disjoint (W p) (W q))))) ⊆
      (((T \ B) ×ˢ (T \ B)).filter (fun yz => yz.1 ≠ yz.2 ∧ ∃ a ∈ B, a ∈ line[ℝ, yz.1, yz.2])) ∪
      (((T \ B) ×ˢ (T \ B)).filter (fun yz => yz.1 ≠ yz.2 ∧
        ∃ p ∈ T \ B, ∃ q ∈ T \ B, p ≠ q ∧ p ∈ line[ℝ, yz.1, yz.2] ∧ q ∈ line[ℝ, yz.1, yz.2] ∧
          ¬ Disjoint (W p) (W q))) := by
    intro yz hyz
    obtain ⟨hyzV, hne, hdisj⟩ := Finset.mem_filter.mp hyz
    rw [Finset.mem_union]
    rcases hdisj with h1 | h2
    · exact Or.inl (Finset.mem_filter.mpr ⟨hyzV, hne, h1⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hyzV, hne, h2⟩)
  have h1 := card_hitB_le T B hT
  have h2 := card_collision_le T B W hT hW
  dsimp only at h1 h2
  calc
    (((T \ B) ×ˢ (T \ B)).filter (fun yz => yz.1 ≠ yz.2 ∧
        ((∃ a ∈ B, a ∈ line[ℝ, yz.1, yz.2]) ∨
         (∃ p ∈ T \ B, ∃ q ∈ T \ B, p ≠ q ∧ p ∈ line[ℝ, yz.1, yz.2] ∧ q ∈ line[ℝ, yz.1, yz.2] ∧
           ¬ Disjoint (W p) (W q))))).card
      ≤ ((((T \ B) ×ˢ (T \ B)).filter (fun yz => yz.1 ≠ yz.2 ∧ ∃ a ∈ B, a ∈ line[ℝ, yz.1, yz.2])) ∪
         (((T \ B) ×ˢ (T \ B)).filter (fun yz => yz.1 ≠ yz.2 ∧
          ∃ p ∈ T \ B, ∃ q ∈ T \ B, p ≠ q ∧ p ∈ line[ℝ, yz.1, yz.2] ∧ q ∈ line[ℝ, yz.1, yz.2] ∧
            ¬ Disjoint (W p) (W q)))).card := Finset.card_le_card hsub
    _ ≤ (((T \ B) ×ˢ (T \ B)).filter (fun yz => yz.1 ≠ yz.2 ∧ ∃ a ∈ B, a ∈ line[ℝ, yz.1, yz.2])).card +
        (((T \ B) ×ˢ (T \ B)).filter (fun yz => yz.1 ≠ yz.2 ∧
          ∃ p ∈ T \ B, ∃ q ∈ T \ B, p ≠ q ∧ p ∈ line[ℝ, yz.1, yz.2] ∧ q ∈ line[ℝ, yz.1, yz.2] ∧
            ¬ Disjoint (W p) (W q))).card := Finset.card_union_le _ _
    _ ≤ 4 * (T \ B).card * B.card + 256 * (T \ B).card * B.card := Nat.add_le_add h1 h2
    _ = 260 * (T \ B).card * B.card := by ring

end Erdos101R2H1Proof

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R1_H2_R1_H1_R2.H1 :=
  Erdos101R2H1Proof.main_proof
