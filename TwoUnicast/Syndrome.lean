module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import TwoUnicast.GF8Field
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Finset.Powerset

@[expose] public section

namespace TwoUnicast.Syndrome

open TwoUnicast.SpecDefs
open TwoUnicast.SpecGate
open TwoUnicast.GF8Field
lemma card_kernel_matrices {n : ℕ} (v : Fin (4 * n) × Fin 3 → ZMod 2) (hv : v ≠ 0) :
    2 ^ (2 * n) * (Finset.univ.filter (fun H : SyndromeMatrix n => H.mulVec v = 0)).card =
      Fintype.card (SyndromeMatrix n) := by
  classical
  have hex : ∃ j₀, v j₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hv (funext hall)
  rcases hex with ⟨j₀, hj₀⟩
  have hvj₀ : v j₀ = 1 := zmod2_eq_one_of_ne_zero hj₀
  let shift (u : Fin (2 * n) → ZMod 2) (H : SyndromeMatrix n) : SyndromeMatrix n :=
    fun r j => if j = j₀ then H r j + u r else H r j
  have hshift_mulVec : ∀ u H, (shift u H).mulVec v = H.mulVec v + u := by
    intro u H
    funext r
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, shift]
    have hsplit : ∀ j, (if j = j₀ then H r j + u r else H r j) * v j =
        H r j * v j + if j = j₀ then u r else 0 := by
      intro j
      by_cases hj : j = j₀
      · subst hj; simp [hvj₀]
      · simp [hj]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hshift_self : ∀ u H, shift u (shift u H) = H := by
    intro u H
    funext r j
    simp only [shift]
    by_cases hj : j = j₀
    · subst hj; simp [add_assoc, zmod2_add_self]
    · simp [hj]
  let e : (Fin (2 * n) → ZMod 2) × {H : SyndromeMatrix n // H.mulVec v = 0} ≃ SyndromeMatrix n :=
    { toFun := fun p => shift p.1 p.2.1
      invFun := fun H => (H.mulVec v, ⟨shift (H.mulVec v) H, by
        rw [hshift_mulVec]
        funext r; exact zmod2_add_self _⟩)
      left_inv := fun ⟨u, ⟨H, hH⟩⟩ => by
        have h1 : (shift u H).mulVec v = u := by rw [hshift_mulVec, hH, zero_add]
        apply Prod.ext
        · exact h1
        · apply Subtype.ext; dsimp only; rw [h1, hshift_self]
      right_inv := fun H => hshift_self (H.mulVec v) H }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      Fintype.card_subtype] at hcard
  exact hcard

lemma card_supported_gf8 {n : ℕ} (E : Finset (Fin (4 * n))) :
    Fintype.card {v : Fin (4 * n) → GF8 // ∀ i, i ∉ E → v i = 0} = 2 ^ (3 * E.card) := by
  classical
  let e : {v : Fin (4 * n) → GF8 // ∀ i, i ∉ E → v i = 0} ≃ (E → GF8) :=
    { toFun := fun v i => v.1 i.1
      invFun := fun f => ⟨fun i => if hi : i ∈ E then f ⟨i, hi⟩ else 0,
        fun i hi => dite_eq_right_iff.mpr (fun h => absurd h hi)⟩
      left_inv := fun ⟨v, hv⟩ => by
        apply Subtype.ext; funext i
        by_cases hi : i ∈ E
        · simp [hi]
        · simp [hi, hv i hi]
      right_inv := fun f => by
        funext ⟨i, hi⟩; simp [hi] }
  rw [Fintype.card_congr e, Fintype.card_fun, card_gf8, Fintype.card_coe]
  calc 8 ^ E.card = (2 ^ 3) ^ E.card := by norm_num
    _ = 2 ^ (3 * E.card) := (pow_mul 2 3 E.card).symm

lemma bad_matrix_frac_bound {n : ℕ} (E : Finset (Fin (4 * n)))
    [DecidablePred (fun H : SyndromeMatrix n => ¬ syndromeGoodOn H E)] :
    ((Finset.univ.filter (fun H : SyndromeMatrix n => ¬ syndromeGoodOn H E)).card : ℝ) /
      (Fintype.card (SyndromeMatrix n) : ℝ) ≤
      min 1 ((2 : ℝ) ^ (3 * E.card) / (2 : ℝ) ^ (2 * n)) := by
  have hMpos : (0 : ℝ) < Fintype.card (SyndromeMatrix n) := by
    exact_mod_cast Fintype.card_pos (α := SyndromeMatrix n)
  apply le_min
  · rw [div_le_one hMpos]
    exact_mod_cast Finset.card_le_univ _
  · let _ : DecidablePred (fun v : Fin (4 * n) → GF8 => (∀ i, i ∉ E → v i = 0) ∧ v ≠ 0) :=
      Classical.decPred _
    let Supp := Finset.univ.filter (fun v : Fin (4 * n) → GF8 => (∀ i, i ∉ E → v i = 0) ∧ v ≠ 0)
    have hsub : Finset.univ.filter (fun H : SyndromeMatrix n => ¬ syndromeGoodOn H E) ⊆
        Supp.biUnion (fun v => Finset.univ.filter (fun H : SyndromeMatrix n => H.mulVec (Function.uncurry v) = 0)) := by
      intro H hH
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, syndromeGoodOn, not_forall] at hH
      rcases hH with ⟨v, hvSupp, hvKer, hvNe⟩
      simp only [Finset.mem_biUnion, Supp, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨v, ⟨hvSupp, hvNe⟩, hvKer⟩
    have hcard_le : (Finset.univ.filter (fun H : SyndromeMatrix n => ¬ syndromeGoodOn H E)).card * 2 ^ (2 * n) ≤
        2 ^ (3 * E.card) * Fintype.card (SyndromeMatrix n) := by
      calc (Finset.univ.filter (fun H : SyndromeMatrix n => ¬ syndromeGoodOn H E)).card * 2 ^ (2 * n)
          ≤ (Supp.biUnion (fun v => Finset.univ.filter (fun H : SyndromeMatrix n => H.mulVec (Function.uncurry v) = 0))).card * 2 ^ (2 * n) :=
            Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
        _ ≤ (∑ v ∈ Supp, (Finset.univ.filter (fun H : SyndromeMatrix n => H.mulVec (Function.uncurry v) = 0)).card) * 2 ^ (2 * n) :=
            Nat.mul_le_mul_right _ Finset.card_biUnion_le
        _ = ∑ v ∈ Supp, 2 ^ (2 * n) * (Finset.univ.filter (fun H : SyndromeMatrix n => H.mulVec (Function.uncurry v) = 0)).card := by
            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro v _; ring
        _ = ∑ _v ∈ Supp, Fintype.card (SyndromeMatrix n) := by
            apply Finset.sum_congr rfl
            intro v hv
            simp only [Supp, Finset.mem_filter, Finset.mem_univ, true_and] at hv
            have hvnz : Function.uncurry v ≠ 0 := by
              intro h0
              apply hv.2
              funext i j
              exact congrFun h0 (i, j)
            exact card_kernel_matrices (Function.uncurry v) hvnz
        _ = Supp.card * Fintype.card (SyndromeMatrix n) := by simp
        _ ≤ 2 ^ (3 * E.card) * Fintype.card (SyndromeMatrix n) := by
            apply Nat.mul_le_mul_right
            have hle : Supp.card ≤ Fintype.card {v : Fin (4 * n) → GF8 // ∀ i, i ∉ E → v i = 0} := by
              classical
              rw [Fintype.card_subtype]
              exact Finset.card_le_card (fun v hv => by
                simp only [Supp, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
                exact hv.1)
            rwa [card_supported_gf8 E] at hle
    have hR : ((Finset.univ.filter (fun H : SyndromeMatrix n => ¬ syndromeGoodOn H E)).card : ℝ) *
        (2 : ℝ) ^ (2 * n) ≤ (2 : ℝ) ^ (3 * E.card) * (Fintype.card (SyndromeMatrix n) : ℝ) := by
      exact_mod_cast hcard_le
    rw [div_le_div_iff₀ hMpos (by positivity)]
    linarith

lemma scalar_min_bound (n j : ℕ) :
    min (1 : ℝ) ((2 : ℝ) ^ (3 * j) / (2 : ℝ) ^ (2 * n)) ≤
      (3 / 2 : ℝ) ^ j * (2 / 3 : ℝ) ^ ((2 * n : ℝ) / 3) := by
  have hL_nn : 0 ≤ min (1 : ℝ) ((2 : ℝ) ^ (3 * j) / (2 : ℝ) ^ (2 * n)) := by positivity
  have hR_nn : 0 ≤ (3 / 2 : ℝ) ^ j * (2 / 3 : ℝ) ^ ((2 * n : ℝ) / 3) := by positivity
  suffices hcube : (min (1 : ℝ) ((2 : ℝ) ^ (3 * j) / (2 : ℝ) ^ (2 * n))) ^ 3 ≤
      ((3 / 2 : ℝ) ^ j * (2 / 3 : ℝ) ^ ((2 * n : ℝ) / 3)) ^ 3 by
    by_contra hlt
    push Not at hlt
    have := pow_lt_pow_left₀ hlt hR_nn (by norm_num : 3 ≠ 0)
    linarith
  have hR3 : ((3 / 2 : ℝ) ^ j * (2 / 3 : ℝ) ^ ((2 * n : ℝ) / 3)) ^ 3 =
      (3 / 2 : ℝ) ^ (3 * j) * (2 / 3 : ℝ) ^ (2 * n) := by
    rw [mul_pow, ← pow_mul, mul_comm j 3]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have hexp : (2 * (n : ℝ)) / 3 * (3 : ℕ) = ((2 * n : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast]
  rw [hR3]
  by_cases hcmp : 3 * j ≤ 2 * n
  · set k := 2 * n - 3 * j
    have hk : 2 * n = 3 * j + k := by omega
    have h1 : (min (1 : ℝ) ((2 : ℝ) ^ (3 * j) / (2 : ℝ) ^ (2 * n))) ^ 3 ≤
        ((2 : ℝ) ^ (3 * j) / (2 : ℝ) ^ (2 * n)) ^ 3 :=
      pow_le_pow_left₀ hL_nn (min_le_right _ _) 3
    have h2 : ((2 : ℝ) ^ (3 * j) / (2 : ℝ) ^ (2 * n)) ^ 3 = (1 / 8 : ℝ) ^ k := by
      rw [hk, pow_add, div_pow]
      have hpos : (2 : ℝ) ^ (3 * j) ≠ 0 := by positivity
      have : ((2 : ℝ) ^ (3 * j) / ((2 : ℝ) ^ (3 * j) * (2 : ℝ) ^ k)) = 1 / (2 : ℝ) ^ k := by
        field_simp [hpos]
      rw [← div_pow, this, one_div_pow, ← pow_mul, mul_comm k 3, pow_mul]
      norm_num
      rw [one_div_pow, one_div]
    have h3 : (3 / 2 : ℝ) ^ (3 * j) * (2 / 3 : ℝ) ^ (2 * n) = (2 / 3 : ℝ) ^ k := by
      rw [hk, pow_add, ← mul_assoc, ← mul_pow]
      norm_num
    rw [h3]
    calc (min (1 : ℝ) ((2 : ℝ) ^ (3 * j) / (2 : ℝ) ^ (2 * n))) ^ 3
        ≤ (1 / 8 : ℝ) ^ k := by linarith
      _ ≤ (2 / 3 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
  · push Not at hcmp
    set k := 3 * j - 2 * n
    have hk : 3 * j = 2 * n + k := by omega
    have h1 : (min (1 : ℝ) ((2 : ℝ) ^ (3 * j) / (2 : ℝ) ^ (2 * n))) ^ 3 ≤ 1 := by
      calc (min (1 : ℝ) ((2 : ℝ) ^ (3 * j) / (2 : ℝ) ^ (2 * n))) ^ 3
          ≤ 1 ^ 3 := pow_le_pow_left₀ hL_nn (min_le_left _ _) 3
        _ = 1 := by norm_num
    have h3 : (3 / 2 : ℝ) ^ (3 * j) * (2 / 3 : ℝ) ^ (2 * n) = (3 / 2 : ℝ) ^ k := by
      rw [hk, pow_add, mul_comm ((3 / 2 : ℝ) ^ (2 * n)), mul_assoc, ← mul_pow]
      norm_num
    rw [h3]
    have hge1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    linarith

lemma sum_coincidence_moment (n : ℕ) :
    (∑ p : (Fin (4 * n) → GF8) × (Fin (4 * n) → GF8),
      (3 / 2 : ℝ) ^ (coincidenceSet p.1 p.2).card) /
      (Fintype.card ((Fin (4 * n) → GF8) × (Fin (4 * n) → GF8)) : ℝ) =
      (17 / 16 : ℝ) ^ (4 * n) := by
  have hinner : ∀ x : Fin (4 * n) → GF8,
      ∑ y : Fin (4 * n) → GF8, (3 / 2 : ℝ) ^ (coincidenceSet x y).card = (17 / 2 : ℝ) ^ (4 * n) := by
    intro x
    have hprod : ∀ y : Fin (4 * n) → GF8,
        (3 / 2 : ℝ) ^ (coincidenceSet x y).card =
          ∏ i : Fin (4 * n), (if x i = y i then (3 / 2 : ℝ) else 1) := by
      intro y
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      rfl
    simp_rw [hprod]
    rw [← Fintype.prod_sum (fun i y => if x i = y then (3 / 2 : ℝ) else 1)]
    have hcoord : ∀ i : Fin (4 * n),
        (∑ y : GF8, if x i = y then (3 / 2 : ℝ) else 1) = 17 / 2 := by
      intro i
      have hsplit : ∑ y : GF8, (if x i = y then (3 / 2 : ℝ) else 1) =
          ∑ y : GF8, ((1 : ℝ) + if y = x i then (1 / 2 : ℝ) else 0) := by
        apply Finset.sum_congr rfl; intro y _
        by_cases h : x i = y
        · subst h; simp; norm_num
        · have h' : y ≠ x i := fun heq => h heq.symm
          simp [h, h']
      rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_gf8]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      norm_num
    simp [hcoord, div_pow]
  rw [Fintype.sum_prod_type]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fun,
      card_gf8, Fintype.card_fin]
  push_cast
  have h8 : (8 : ℝ) ^ (4 * n) ≠ 0 := by positivity
  calc (8 : ℝ) ^ (4 * n) * (17 / 2 : ℝ) ^ (4 * n) / ((8 : ℝ) ^ (4 * n) * (8 : ℝ) ^ (4 * n))
      = (17 / 2 : ℝ) ^ (4 * n) / (8 : ℝ) ^ (4 * n) := by
          rw [mul_div_mul_left _ _ h8]
    _ = ((17 / 2 : ℝ) / 8) ^ (4 * n) := (div_pow _ _ _).symm
    _ = (17 / 16 : ℝ) ^ (4 * n) := by norm_num

lemma rho_pow_bound (n : ℕ) :
    (17 / 16 : ℝ) ^ (4 * n) * (2 / 3 : ℝ) ^ ((2 * n : ℝ) / 3) ≤ (2 : ℝ) ^ (-(n : ℝ) / 27) := by
  have hL_nn : 0 ≤ (17 / 16 : ℝ) ^ (4 * n) * (2 / 3 : ℝ) ^ ((2 * n : ℝ) / 3) := by positivity
  have hR_nn : 0 ≤ (2 : ℝ) ^ (-(n : ℝ) / 27) := by positivity
  suffices h27 : ((17 / 16 : ℝ) ^ (4 * n) * (2 / 3 : ℝ) ^ ((2 * n : ℝ) / 3)) ^ 27 ≤
      ((2 : ℝ) ^ (-(n : ℝ) / 27)) ^ 27 by
    by_contra hlt
    push Not at hlt
    have := pow_lt_pow_left₀ hlt hR_nn (by norm_num : 27 ≠ 0)
    linarith
  have hL27 : ((17 / 16 : ℝ) ^ (4 * n) * (2 / 3 : ℝ) ^ ((2 * n : ℝ) / 3)) ^ 27 =
      ((17 / 16 : ℝ) ^ 108 * (2 / 3 : ℝ) ^ 18) ^ n := by
    rw [mul_pow, ← pow_mul, ← Real.rpow_natCast _ 27, ← Real.rpow_mul (by positivity)]
    have hexp : (2 * (n : ℝ)) / 3 * (27 : ℕ) = ((18 * n : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast, mul_pow, ← pow_mul, ← pow_mul]
    congr 1; congr 1; ring
  have hR27 : ((2 : ℝ) ^ (-(n : ℝ) / 27)) ^ 27 = (1 / 2 : ℝ) ^ n := by
    rw [← Real.rpow_natCast _ 27, ← Real.rpow_mul (by norm_num)]
    have hexp : (-(n : ℝ) / 27) * (27 : ℕ) = -(n : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div_pow, one_div]
  rw [hL27, hR27]
  apply pow_le_pow_left₀ (by positivity)
  norm_num

theorem lemSyndromeExistence_proof : lemSyndromeExistenceStmt := by
  intro n _hn
  classical
  have hMpos : (0 : ℝ) < Fintype.card (SyndromeMatrix n) := by
    exact_mod_cast Fintype.card_pos (α := SyndromeMatrix n)
  have hXYpos : (0 : ℝ) < Fintype.card ((Fin (4 * n) → GF8) × (Fin (4 * n) → GF8)) := by
    exact_mod_cast Fintype.card_pos (α := (Fin (4 * n) → GF8) × (Fin (4 * n) → GF8))
  -- Double counting average of syndromeFailFrac over all H
  have havg : (∑ H : SyndromeMatrix n, syndromeFailFrac H) / (Fintype.card (SyndromeMatrix n) : ℝ) ≤
      (2 : ℝ) ^ (-(n : ℝ) / 27) := by
    have hswap : (∑ H : SyndromeMatrix n, syndromeFailFrac H) / (Fintype.card (SyndromeMatrix n) : ℝ) =
        (∑ p : (Fin (4 * n) → GF8) × (Fin (4 * n) → GF8),
          ((Finset.univ.filter (fun H : SyndromeMatrix n => ¬ syndromeGoodOn H (coincidenceSet p.1 p.2))).card : ℝ) /
            (Fintype.card (SyndromeMatrix n) : ℝ)) /
          (Fintype.card ((Fin (4 * n) → GF8) × (Fin (4 * n) → GF8)) : ℝ) := by
      unfold syndromeFailFrac
      simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
      rw [Finset.sum_comm]
      ring
    rw [hswap]
    calc (∑ p : (Fin (4 * n) → GF8) × (Fin (4 * n) → GF8),
            ((Finset.univ.filter (fun H : SyndromeMatrix n => ¬ syndromeGoodOn H (coincidenceSet p.1 p.2))).card : ℝ) /
              (Fintype.card (SyndromeMatrix n) : ℝ)) /
            (Fintype.card ((Fin (4 * n) → GF8) × (Fin (4 * n) → GF8)) : ℝ)
        ≤ (∑ p : (Fin (4 * n) → GF8) × (Fin (4 * n) → GF8),
            (3 / 2 : ℝ) ^ (coincidenceSet p.1 p.2).card * (2 / 3 : ℝ) ^ ((2 * n : ℝ) / 3)) /
            (Fintype.card ((Fin (4 * n) → GF8) × (Fin (4 * n) → GF8)) : ℝ) := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hXYpos)
          apply Finset.sum_le_sum; intro p _
          exact le_trans (bad_matrix_frac_bound (coincidenceSet p.1 p.2))
            (scalar_min_bound n (coincidenceSet p.1 p.2).card)
      _ = ((∑ p : (Fin (4 * n) → GF8) × (Fin (4 * n) → GF8),
              (3 / 2 : ℝ) ^ (coincidenceSet p.1 p.2).card) /
            (Fintype.card ((Fin (4 * n) → GF8) × (Fin (4 * n) → GF8)) : ℝ)) *
            (2 / 3 : ℝ) ^ ((2 * n : ℝ) / 3) := by
          rw [← Finset.sum_mul, mul_div_right_comm]
      _ = (17 / 16 : ℝ) ^ (4 * n) * (2 / 3 : ℝ) ^ ((2 * n : ℝ) / 3) := by
          rw [sum_coincidence_moment n]
      _ ≤ (2 : ℝ) ^ (-(n : ℝ) / 27) := rho_pow_bound n
  by_contra hno
  push Not at hno
  have hgt : (2 : ℝ) ^ (-(n : ℝ) / 27) <
      (∑ H : SyndromeMatrix n, syndromeFailFrac H) / (Fintype.card (SyndromeMatrix n) : ℝ) := by
    rw [lt_div_iff₀ hMpos]
    have hlt : ∑ _H : SyndromeMatrix n, (2 : ℝ) ^ (-(n : ℝ) / 27) <
        ∑ H : SyndromeMatrix n, syndromeFailFrac H := by
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro H _; exact hno H
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] using hlt
  linarith

abbrev VecGF8 (n : ℕ) : Type := Fin (4 * n) → GF8

def vecMul {n : ℕ} (a b : VecGF8 n) : VecGF8 n := fun i => gf8Mul (a i) (b i)

def packPairs {n : ℕ} (x y : VecGF8 n) : Fin n → Fin 4 → UnorderedPairGF8 :=
  fun b j => mkUnorderedPair (x ⟨4 * b.val + j.val, by omega⟩) (y ⟨4 * b.val + j.val, by omega⟩)

def unpackPairSum {n : ℕ} (v : Fin n → Fin 4 → UnorderedPairGF8) : VecGF8 n :=
  fun i => unorderedPairSum (v ⟨i.val / 4, by omega⟩ ⟨i.val % 4, Nat.mod_lt _ (by norm_num)⟩)

def unpackPairMul {n : ℕ} (v : Fin n → Fin 4 → UnorderedPairGF8) : VecGF8 n :=
  fun i => unorderedPairMul (v ⟨i.val / 4, by omega⟩ ⟨i.val % 4, Nat.mod_lt _ (by norm_num)⟩)

lemma unpackPairSum_pack {n : ℕ} (x y : VecGF8 n) : unpackPairSum (packPairs x y) = x + y := by
  funext i
  dsimp only [unpackPairSum, packPairs, Pi.add_apply]
  rw [unorderedPairSum_mk]
  have hi : (⟨4 * (i.val / 4) + i.val % 4, by omega⟩ : Fin (4 * n)) = i := by
    apply Fin.ext; dsimp only; omega
  rw [hi]

lemma unpackPairMul_pack {n : ℕ} (x y : VecGF8 n) : unpackPairMul (packPairs x y) = vecMul x y := by
  funext i
  dsimp only [unpackPairMul, packPairs, vecMul]
  rw [unorderedPairMul_mk]
  have hi : (⟨4 * (i.val / 4) + i.val % 4, by omega⟩ : Fin (4 * n)) = i := by
    apply Fin.ext; dsimp only; omega
  rw [hi]

lemma card_vecGF8 (n : ℕ) : Fintype.card (VecGF8 n) = 2 ^ (12 * n) := by
  rw [Fintype.card_fun, card_gf8, Fintype.card_fin]
  calc 8 ^ (4 * n) = (2 ^ 3) ^ (4 * n) := by norm_num
    _ = 2 ^ (12 * n) := by rw [← pow_mul]; congr 1; ring

noncomputable def decodeT_field {n : ℕ} (H : SyndromeMatrix n)
    (aWord : VecGF8 n × VecGF8 n × (Fin (2 * n) → ZMod 2))
    (bWord : VecGF8 n × VecGF8 n) :
    (VecGF8 n × VecGF8 n) × VecGF8 n × VecGF8 n :=
  open Classical in
  let x := aWord.1
  let vA := aWord.2.1
  let syn := aWord.2.2
  let y := bWord.1
  let vB := bWord.2
  let αKnown : VecGF8 n := fun i =>
    if x i = y i then 0 else gf8Mul (vA i + vB i) (gf8Inv (x i + y i))
  let target : Fin (2 * n) → ZMod 2 := syn + H.mulVec (Function.uncurry αKnown)
  let αErased : VecGF8 n :=
    if h : ∃ u : VecGF8 n, (∀ i, i ∉ coincidenceSet x y → u i = 0) ∧
        H.mulVec (Function.uncurry u) = target
    then Classical.choose h
    else 0
  let αRec : VecGF8 n := αKnown + αErased
  let βRec : VecGF8 n := vA + vecMul αRec x
  ((αRec, βRec), x, y)

lemma decodeT_field_exact {n : ℕ} (H : SyndromeMatrix n)
    (α β x y : VecGF8 n) (hgood : syndromeGoodOn H (coincidenceSet x y)) :
    decodeT_field H (x, vecMul α x + β, H.mulVec (Function.uncurry α)) (y, vecMul α y + β) =
      ((α, β), x, y) := by
  classical
  dsimp only [decodeT_field]
  set αKnown : VecGF8 n := fun i =>
    if x i = y i then 0
    else gf8Mul ((vecMul α x + β) i + (vecMul α y + β) i) (gf8Inv (x i + y i))
  let αTrueErased : VecGF8 n := fun i => if x i = y i then α i else 0
  have hknown_eq : ∀ i, αKnown i = if x i = y i then 0 else α i := by
    intro i
    dsimp only [αKnown]
    split_ifs with hxy
    · rfl
    · exact gf8_recover_slope (α i) (β i) (x i) (y i) hxy
  have hsum_α : αKnown + αTrueErased = α := by
    funext i
    dsimp only [Pi.add_apply, αTrueErased]
    rw [hknown_eq i]
    split_ifs <;> simp
  have hsupp_true : ∀ i, i ∉ coincidenceSet x y → αTrueErased i = 0 := by
    intro i hi
    simp only [coincidenceSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp [αTrueErased, hi]
  have hsyn_true : H.mulVec (Function.uncurry αTrueErased) =
      H.mulVec (Function.uncurry α) + H.mulVec (Function.uncurry αKnown) := by
    have hun : Function.uncurry αKnown + Function.uncurry αTrueErased = Function.uncurry α := by
      funext ⟨i, j⟩
      exact congrFun (congrFun hsum_α i) j
    have hmul : H.mulVec (Function.uncurry αKnown) + H.mulVec (Function.uncurry αTrueErased) =
        H.mulVec (Function.uncurry α) := by
      rw [← Matrix.mulVec_add, hun]
    funext r
    have hr := congrFun hmul r
    calc (H.mulVec (Function.uncurry αTrueErased)) r
        = (H.mulVec (Function.uncurry αKnown) r + H.mulVec (Function.uncurry αKnown) r) +
          H.mulVec (Function.uncurry αTrueErased) r := by rw [zmod2_add_self, zero_add]
      _ = H.mulVec (Function.uncurry αKnown) r +
          (H.mulVec (Function.uncurry αKnown) r + H.mulVec (Function.uncurry αTrueErased) r) := by
            rw [add_assoc]
      _ = H.mulVec (Function.uncurry αKnown) r + H.mulVec (Function.uncurry α) r := by
            rw [← Pi.add_apply, hr]
      _ = H.mulVec (Function.uncurry α) r + H.mulVec (Function.uncurry αKnown) r := add_comm _ _
  have hex : ∃ u : VecGF8 n, (∀ i, i ∉ coincidenceSet x y → u i = 0) ∧
      H.mulVec (Function.uncurry u) =
        H.mulVec (Function.uncurry α) + H.mulVec (Function.uncurry αKnown) :=
    ⟨αTrueErased, hsupp_true, hsyn_true⟩
  have hchoose_eq : Classical.choose hex = αTrueErased := by
    have hspec := Classical.choose_spec hex
    have hdiff_supp : ∀ i, i ∉ coincidenceSet x y → (Classical.choose hex + αTrueErased) i = 0 := by
      intro i hi
      simp [Pi.add_apply, hspec.1 i hi, hsupp_true i hi]
    have hdiff_ker : H.mulVec (Function.uncurry (Classical.choose hex + αTrueErased)) = 0 := by
      have hun : Function.uncurry (Classical.choose hex + αTrueErased) =
          Function.uncurry (Classical.choose hex) + Function.uncurry αTrueErased := by
        funext ⟨i, j⟩; rfl
      rw [hun, Matrix.mulVec_add, hspec.2, hsyn_true]
      funext r; exact zmod2_add_self _
    have h0 := hgood (Classical.choose hex + αTrueErased) hdiff_supp hdiff_ker
    funext i
    exact (gf8_eq_iff_add_eq_zero _ _).mpr (congrFun h0 i)
  simp only [dite_eq_left_of_eq_true (eq_true hex), hchoose_eq, hsum_α]
  refine Prod.ext (Prod.ext rfl ?_) rfl
  funext i
  exact gf8_recover_intercept (α i) (β i) (x i)

lemma vecGF8_add_self {n : ℕ} (a : VecGF8 n) : a + a = 0 := by
  funext i; exact gf8_add_self (a i)

lemma coincidenceSet_eq_zeroSet {n : ℕ} (x y : VecGF8 n) :
    coincidenceSet x y = zeroSet (x + y) := by
  ext i
  simp only [coincidenceSet, zeroSet, Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply]
  exact gf8_eq_iff_add_eq_zero (x i) (y i)

lemma badZ_frac_eq_syndromeFailFrac {n : ℕ} (H : SyndromeMatrix n)
    [DecidablePred (fun z : VecGF8 n => ¬ syndromeGoodOn H (zeroSet z))] :
    ((Finset.univ.filter (fun z : VecGF8 n => ¬ syndromeGoodOn H (zeroSet z))).card : ℝ) /
      (Fintype.card (VecGF8 n) : ℝ) = syndromeFailFrac H := by
  let badZ := Finset.univ.filter (fun z : VecGF8 n => ¬ syndromeGoodOn H (zeroSet z))
  let _ := Classical.decPred (fun p : VecGF8 n × VecGF8 n => ¬ syndromeGoodOn H (coincidenceSet p.1 p.2))
  let badXY := Finset.univ.filter (fun p : VecGF8 n × VecGF8 n => ¬ syndromeGoodOn H (coincidenceSet p.1 p.2))
  have hbij : badXY.card = Fintype.card (VecGF8 n) * badZ.card := by
    have hEq : badXY.card = ((Finset.univ : Finset (VecGF8 n)) ×ˢ badZ).card := by
      refine Finset.card_bij (fun p _ => (p.1, p.1 + p.2)) ?_ ?_ ?_
      · intro p hp
        simp only [badXY, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [badZ, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter]
        rwa [← coincidenceSet_eq_zeroSet]
      · intro p₁ _ p₂ _ heq
        rcases Prod.mk.inj heq with ⟨h1, h2⟩
        apply Prod.ext h1
        rw [h1] at h2
        have := congrArg (p₂.1 + ·) h2
        simpa [← add_assoc, vecGF8_add_self] using this
      · intro q hq
        rcases q with ⟨q1, q2⟩
        simp only [badZ, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at hq
        refine ⟨(q1, q1 + q2), ?_, ?_⟩
        · simp only [badXY, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [coincidenceSet_eq_zeroSet]
          have : q1 + (q1 + q2) = q2 := by rw [← add_assoc, vecGF8_add_self, zero_add]
          rwa [this]
        · refine Prod.ext rfl ?_
          dsimp only
          rw [← add_assoc, vecGF8_add_self, zero_add]
    rw [hEq, Finset.card_product, Finset.card_univ]
  unfold syndromeFailFrac
  have hpos : (Fintype.card (VecGF8 n) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := VecGF8 n)).ne'
  have hbad_eq : ((@Finset.filter _ (fun p : VecGF8 n × VecGF8 n => ¬ syndromeGoodOn H (coincidenceSet p.1 p.2))
      (Classical.decPred _) Finset.univ).card : ℝ) = (badXY.card : ℝ) := rfl
  rw [hbad_eq, hbij, Fintype.card_prod]
  push_cast
  rw [mul_div_mul_left _ _ hpos]

lemma exists_shift_cover {n : ℕ} (Idx : Type) [Fintype Idx] (hK : 324 < Fintype.card Idx)
    (hn : 0 < n) (H : SyndromeMatrix n)
    (hH : syndromeFailFrac H ≤ (2 : ℝ) ^ (-(n : ℝ) / 27)) :
    ∃ T : Idx → VecGF8 n, ∀ z : VecGF8 n, ∃ j : Idx, syndromeGoodOn H (zeroSet (z + T j)) := by
  classical
  let K : ℕ := Fintype.card Idx
  let badZ := Finset.univ.filter (fun z : VecGF8 n => ¬ syndromeGoodOn H (zeroSet z))
  have hbadZ_frac : (badZ.card : ℝ) / (Fintype.card (VecGF8 n) : ℝ) ≤ (2 : ℝ) ^ (-(n : ℝ) / 27) :=
    le_trans (le_of_eq (badZ_frac_eq_syndromeFailFrac H)) hH
  let uncov (T : Idx → VecGF8 n) : ℕ :=
    (Finset.univ.filter (fun z : VecGF8 n => ∀ j : Idx, z + T j ∈ badZ)).card
  have hsum_uncov : ∑ T : Idx → VecGF8 n, uncov T =
      Fintype.card (VecGF8 n) * badZ.card ^ K := by
    simp only [uncov, Finset.card_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ z : VecGF8 n,
        (∑ T : Idx → VecGF8 n, if ∀ j : Idx, z + T j ∈ badZ then 1 else 0) = badZ.card ^ K := by
      intro z
      rw [← Finset.card_filter]
      let S : Finset (VecGF8 n) := badZ.image (fun w => z + w)
      have hS_card : S.card = badZ.card := by
        apply Finset.card_image_of_injective
        intro w₁ w₂ heq
        have := congrArg (z + ·) heq
        simpa [← add_assoc, vecGF8_add_self] using this
      have hset : Finset.univ.filter (fun T : Idx → VecGF8 n => ∀ j : Idx, z + T j ∈ badZ) =
          Fintype.piFinset (fun _ : Idx => S) := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, S, Finset.mem_image]
        constructor
        · intro h j
          exact ⟨z + T j, h j, by rw [← add_assoc, vecGF8_add_self, zero_add]⟩
        · intro h j
          rcases h j with ⟨w, hw, hzw⟩
          rw [← hzw, ← add_assoc, vecGF8_add_self, zero_add]
          exact hw
      rw [hset, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, hS_card]
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hcardT : Fintype.card (Idx → VecGF8 n) = (Fintype.card (VecGF8 n)) ^ K := by
    rw [Fintype.card_fun]
  have hlt_real : ((∑ T : Idx → VecGF8 n, uncov T : ℕ) : ℝ) <
      (Fintype.card (Idx → VecGF8 n) : ℝ) := by
    rw [hsum_uncov, hcardT]
    push_cast
    have hVpos : (0 : ℝ) < (Fintype.card (VecGF8 n) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := VecGF8 n)
    have hVK_pos : (0 : ℝ) < (Fintype.card (VecGF8 n) : ℝ) ^ K := pow_pos hVpos K
    rw [← div_lt_one hVK_pos, mul_div_assoc, ← div_pow]
    have hpow_le : ((badZ.card : ℝ) / (Fintype.card (VecGF8 n) : ℝ)) ^ K ≤
        ((2 : ℝ) ^ (-(n : ℝ) / 27)) ^ K :=
      pow_le_pow_left₀ (by positivity) hbadZ_frac K
    have hV_eq : (Fintype.card (VecGF8 n) : ℝ) = (2 : ℝ) ^ ((12 * n : ℕ) : ℝ) := by
      rw [card_vecGF8, Real.rpow_natCast]; push_cast; rfl
    have hcomb : (Fintype.card (VecGF8 n) : ℝ) * ((2 : ℝ) ^ (-(n : ℝ) / 27)) ^ K =
        (2 : ℝ) ^ ((12 - (K : ℝ) / 27) * (n : ℝ)) := by
      have hKpow : ((2 : ℝ) ^ (-(n : ℝ) / 27)) ^ K =
          (2 : ℝ) ^ ((-(n : ℝ) / 27) * (K : ℝ)) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(n : ℝ) / 27)) K, ← Real.rpow_mul (by norm_num)]
      rw [hV_eq, hKpow, ← Real.rpow_add (by norm_num)]
      congr 1; push_cast; ring
    have hlt1 : (2 : ℝ) ^ ((12 - (K : ℝ) / 27) * (n : ℝ)) < 1 := by
      have hKR : (324 : ℝ) < (K : ℝ) := by exact_mod_cast hK
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hneg : (12 - (K : ℝ) / 27) * (n : ℝ) < 0 :=
        mul_neg_of_neg_of_pos (by linarith) hnR
      calc (2 : ℝ) ^ ((12 - (K : ℝ) / 27) * (n : ℝ)) < (2 : ℝ) ^ (0 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hneg
        _ = 1 := Real.rpow_zero _
    calc (Fintype.card (VecGF8 n) : ℝ) * ((badZ.card : ℝ) / (Fintype.card (VecGF8 n) : ℝ)) ^ K
        ≤ (Fintype.card (VecGF8 n) : ℝ) * ((2 : ℝ) ^ (-(n : ℝ) / 27)) ^ K :=
          mul_le_mul_of_nonneg_left hpow_le (le_of_lt hVpos)
      _ = (2 : ℝ) ^ ((12 - (K : ℝ) / 27) * (n : ℝ)) := hcomb
      _ < 1 := hlt1
  have hlt_nat : ∑ T : Idx → VecGF8 n, uncov T < Fintype.card (Idx → VecGF8 n) := by
    exact_mod_cast hlt_real
  by_contra hno
  push Not at hno
  have hge1 : ∀ T : Idx → VecGF8 n, 1 ≤ uncov T := by
    intro T
    obtain ⟨z, hz⟩ := hno T
    exact Finset.card_pos.mpr ⟨z, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, badZ]; exact hz⟩
  have hsum_ge : Fintype.card (Idx → VecGF8 n) ≤ ∑ T : Idx → VecGF8 n, uncov T := by
    calc Fintype.card (Idx → VecGF8 n) = ∑ _T : Idx → VecGF8 n, 1 := by simp
      _ ≤ ∑ T : Idx → VecGF8 n, uncov T := Finset.sum_le_sum (fun T _ => hge1 T)
  omega

end TwoUnicast.Syndrome
