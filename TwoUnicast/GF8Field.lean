module

public import TwoUnicast.SpecGate
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace TwoUnicast.GF8Field

open TwoUnicast.SpecDefs
open TwoUnicast.SpecGate

/-!
# Finite Field $\mathbb{F}_8 = \mathbb{F}_2[t]/(t^3 + t + 1)$, Unordered Pairs, and Fiber Control
-/

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

lemma zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  fin_cases a <;> fin_cases b <;> rfl

lemma zmod2_eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl h
  · rfl

lemma gf8_add_self (a : GF8) : a + a = 0 := by
  funext i; exact zmod2_add_self (a i)

lemma gf8_sub_eq_add (a b : GF8) : a - b = a + b := by
  funext i; exact zmod2_sub_eq_add (a i) (b i)

lemma gf8_add_cancel_right (a b : GF8) : (a + b) + b = a := by
  rw [add_assoc, gf8_add_self, add_zero]

lemma gf8_add_cancel_left (a b : GF8) : a + (a + b) = b := by
  rw [← add_assoc, gf8_add_self, zero_add]

lemma gf8_eq_iff_add_eq_zero (a b : GF8) : a = b ↔ a + b = 0 := by
  constructor
  · rintro rfl; exact gf8_add_self a
  · intro h
    have := congrArg (· + b) h
    rw [gf8_add_cancel_right, zero_add] at this
    exact this

lemma gf8Mul_comm (a b : GF8) : gf8Mul a b = gf8Mul b a := by
  funext i; fin_cases i <;> simp [gf8Mul] <;> ring

lemma gf8Mul_assoc (a b c : GF8) : gf8Mul (gf8Mul a b) c = gf8Mul a (gf8Mul b c) := by
  funext i
  fin_cases i <;> simp [gf8Mul] <;>
    (have h0 := a 0; have h1 := a 1; have h2 := a 2;
     have k0 := b 0; have k1 := b 1; have k2 := b 2;
     have m0 := c 0; have m1 := c 1; have m2 := c 2;
     ring)

lemma gf8Mul_add (a b c : GF8) : gf8Mul a (b + c) = gf8Mul a b + gf8Mul a c := by
  funext i; fin_cases i <;> simp [gf8Mul] <;> ring

lemma gf8_add_mul (a b c : GF8) : gf8Mul (a + b) c = gf8Mul a c + gf8Mul b c := by
  rw [gf8Mul_comm, gf8Mul_add, gf8Mul_comm c a, gf8Mul_comm c b]

lemma gf8Mul_one (a : GF8) : gf8Mul a gf8One = a := by
  funext i; fin_cases i <;> simp [gf8Mul, gf8One]

lemma gf8_one_mul (a : GF8) : gf8Mul gf8One a = a := by
  rw [gf8Mul_comm, gf8Mul_one]

lemma gf8Mul_zero (a : GF8) : gf8Mul a 0 = 0 := by
  funext i; fin_cases i <;> simp [gf8Mul]

lemma gf8_zero_mul (a : GF8) : gf8Mul 0 a = 0 := by
  rw [gf8Mul_comm, gf8Mul_zero]

def gf8Sq (a : GF8) : GF8 := gf8Mul a a

def gf8Inv (a : GF8) : GF8 := gf8Mul (gf8Sq a) (gf8Sq (gf8Sq a))

def gf8OfBits (b0 b1 b2 : ZMod 2) : GF8
  | ⟨0, _⟩ => b0
  | ⟨1, _⟩ => b1
  | ⟨2, _⟩ => b2

lemma gf8_eq_ofBits (a : GF8) : a = gf8OfBits (a 0) (a 1) (a 2) := by
  funext i; fin_cases i <;> rfl

lemma gf8Mul_inv_cancel {a : GF8} (ha : a ≠ 0) : gf8Mul a (gf8Inv a) = gf8One := by
  rw [gf8_eq_ofBits a] at ha ⊢
  generalize a 0 = b0 at ha ⊢
  generalize a 1 = b1 at ha ⊢
  generalize a 2 = b2 at ha ⊢
  fin_cases b0 <;> fin_cases b1 <;> fin_cases b2
  · exact absurd (by funext i; fin_cases i <;> rfl) ha
  all_goals (funext i; fin_cases i <;> decide)

lemma gf8_inv_mul_cancel {a : GF8} (ha : a ≠ 0) : gf8Mul (gf8Inv a) a = gf8One := by
  rw [gf8Mul_comm]; exact gf8Mul_inv_cancel ha

lemma gf8Mul_eq_zero_iff (a b : GF8) : gf8Mul a b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      have := congrArg (gf8Mul (gf8Inv a)) h
      rw [← gf8Mul_assoc, gf8_inv_mul_cancel ha, gf8_one_mul, gf8Mul_zero] at this
      exact this
  · rintro (rfl | rfl)
    · exact gf8_zero_mul _
    · exact gf8Mul_zero _

lemma gf8Sq_injective : Function.Injective gf8Sq := by
  intro a b h
  have h1 : gf8Sq (a + b) = 0 := by
    unfold gf8Sq
    rw [gf8_add_mul, gf8Mul_add, gf8Mul_add, gf8Mul_comm b a]
    have hcross : gf8Mul a b + gf8Mul a b = 0 := gf8_add_self _
    have hsq : gf8Mul a a + gf8Mul b b = 0 := by
      rw [← gf8_eq_iff_add_eq_zero]; exact h
    calc (gf8Mul a a + gf8Mul a b) + (gf8Mul a b + gf8Mul b b)
        = (gf8Mul a a + gf8Mul b b) + (gf8Mul a b + gf8Mul a b) := by abel
      _ = 0 + 0 := by rw [hsq, hcross]
      _ = 0 := by simp
  have h2 := (gf8Mul_eq_zero_iff (a + b) (a + b)).mp h1
  have h3 : a + b = 0 := by rcases h2 with h2 | h2 <;> exact h2
  exact (gf8_eq_iff_add_eq_zero a b).mpr h3

lemma card_gf8 : Fintype.card GF8 = 8 := by
  simp [GF8, ZMod.card]

/-! ## Quadratic Identity (6) and Exact Decoder Algebra -/

lemma gf8_quad_identity (α β x y z : GF8) :
    gf8Mul z z + gf8Mul (α + x + y) z + (β + gf8Mul x y) =
      gf8Mul α z + β + gf8Mul (z + x) (z + y) := by
  rw [gf8_add_mul, gf8_add_mul, gf8_add_mul, gf8Mul_add, gf8Mul_add, gf8Mul_comm z y]
  calc gf8Mul z z + (gf8Mul α z + gf8Mul x z + gf8Mul y z) + (β + gf8Mul x y)
      = gf8Mul α z + β + gf8Mul z z + gf8Mul x z + gf8Mul y z + gf8Mul x y := by abel
    _ = gf8Mul α z + β + (gf8Mul z z + gf8Mul y z + (gf8Mul x z + gf8Mul x y)) := by abel

lemma gf8_quad_at_x (α β x y : GF8) :
    gf8Mul x x + gf8Mul (α + x + y) x + (β + gf8Mul x y) = gf8Mul α x + β := by
  rw [gf8_quad_identity α β x y x, gf8_add_self, gf8_zero_mul, add_zero]

lemma gf8_quad_at_y (α β x y : GF8) :
    gf8Mul y y + gf8Mul (α + x + y) y + (β + gf8Mul x y) = gf8Mul α y + β := by
  rw [gf8_quad_identity α β x y y, gf8_add_self, gf8Mul_zero, add_zero]

lemma gf8_recover_e_from_point (d e z v : GF8) (hv : gf8Mul z z + gf8Mul d z + e = v) :
    v + gf8Mul z z + gf8Mul d z = e := by
  rw [← hv]
  calc gf8Mul z z + gf8Mul d z + e + gf8Mul z z + gf8Mul d z
      = e + (gf8Mul z z + gf8Mul z z) + (gf8Mul d z + gf8Mul d z) := by abel
    _ = e := by rw [gf8_add_self, gf8_add_self, add_zero, add_zero]

lemma gf8_recover_slope (α β x y : GF8) (hne : x ≠ y) :
    gf8Mul ((gf8Mul α x + β) + (gf8Mul α y + β)) (gf8Inv (x + y)) = α := by
  have hxy : x + y ≠ 0 := by
    intro h0; exact hne ((gf8_eq_iff_add_eq_zero x y).mpr h0)
  have hdiff : (gf8Mul α x + β) + (gf8Mul α y + β) = gf8Mul α (x + y) := by
    rw [gf8Mul_add]
    calc gf8Mul α x + β + (gf8Mul α y + β)
        = gf8Mul α x + gf8Mul α y + (β + β) := by abel
      _ = gf8Mul α x + gf8Mul α y := by rw [gf8_add_self, add_zero]
  rw [hdiff, gf8Mul_assoc, gf8Mul_inv_cancel hxy, gf8Mul_one]

lemma gf8_recover_intercept (α β x : GF8) :
    (gf8Mul α x + β) + gf8Mul α x = β := by
  calc gf8Mul α x + β + gf8Mul α x
      = β + (gf8Mul α x + gf8Mul α x) := by abel
    _ = β := by rw [gf8_add_self, add_zero]

/-! ## Unordered Pairs of $\mathbb{F}_8$ (`36` pairs, `36^4 ≤ 2^21`) -/

def gf8ToFin (a : GF8) : Fin 8 :=
  ⟨(a 0).val + 2 * (a 1).val + 4 * (a 2).val, by
    have h0 : (a 0).val < 2 := ZMod.val_lt _
    have h1 : (a 1).val < 2 := ZMod.val_lt _
    have h2 : (a 2).val < 2 := ZMod.val_lt _
    omega⟩

def gf8OfFin (k : Fin 8) : GF8
  | ⟨0, _⟩ => ((k.val % 2 : ℕ) : ZMod 2)
  | ⟨1, _⟩ => (((k.val / 2) % 2 : ℕ) : ZMod 2)
  | ⟨2, _⟩ => ((k.val / 4 : ℕ) : ZMod 2)

def gf8EquivFin8 : GF8 ≃ Fin 8 where
  toFun := gf8ToFin
  invFun := gf8OfFin
  left_inv a := by
    rw [gf8_eq_ofBits a]
    generalize a 0 = b0; generalize a 1 = b1; generalize a 2 = b2
    fin_cases b0 <;> fin_cases b1 <;> fin_cases b2 <;>
      (funext i; fin_cases i <;> decide)
  right_inv k := by
    fin_cases k <;> decide

lemma gf8OfFin_gf8ToFin (x : GF8) : gf8OfFin (gf8ToFin x) = x :=
  gf8EquivFin8.left_inv x

abbrev UnorderedPairGF8 : Type := {p : Fin 8 × Fin 8 // p.1 ≤ p.2}

def mkUnorderedPair (x y : GF8) : UnorderedPairGF8 :=
  let ix := gf8ToFin x
  let iy := gf8ToFin y
  if h : ix ≤ iy then ⟨(ix, iy), h⟩ else ⟨(iy, ix), le_of_not_ge h⟩

def unorderedPairSum (u : UnorderedPairGF8) : GF8 :=
  gf8OfFin u.1.1 + gf8OfFin u.1.2

def unorderedPairMul (u : UnorderedPairGF8) : GF8 :=
  gf8Mul (gf8OfFin u.1.1) (gf8OfFin u.1.2)

lemma unorderedPairSum_mk (x y : GF8) : unorderedPairSum (mkUnorderedPair x y) = x + y := by
  dsimp only [unorderedPairSum, mkUnorderedPair]
  split_ifs
  · dsimp only; rw [gf8OfFin_gf8ToFin, gf8OfFin_gf8ToFin]
  · dsimp only; rw [gf8OfFin_gf8ToFin, gf8OfFin_gf8ToFin, add_comm]

lemma unorderedPairMul_mk (x y : GF8) : unorderedPairMul (mkUnorderedPair x y) = gf8Mul x y := by
  dsimp only [unorderedPairMul, mkUnorderedPair]
  split_ifs
  · dsimp only; rw [gf8OfFin_gf8ToFin, gf8OfFin_gf8ToFin]
  · dsimp only; rw [gf8OfFin_gf8ToFin, gf8OfFin_gf8ToFin, gf8Mul_comm]

lemma card_unorderedPairGF8 : Fintype.card UnorderedPairGF8 = 36 := by
  decide

lemma card_four_unorderedPairs_le : Fintype.card (Fin 4 → UnorderedPairGF8) ≤ 2 ^ 21 := by
  rw [Fintype.card_fun, card_unorderedPairGF8, Fintype.card_fin]
  norm_num

end TwoUnicast.GF8Field
