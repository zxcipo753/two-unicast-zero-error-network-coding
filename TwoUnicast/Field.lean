module

public import TwoUnicast.Syndrome
public import TwoUnicast.Wiring

@[expose] public section
noncomputable section
namespace TwoUnicast.Field
open SpecDefs Syndrome GF8Field

abbrev Point (n : ℕ) := VecGF8 n × VecGF8 n
abbrev Mark (n : ℕ) := Fin (2*n) → ZMod 2
abbrev Pairs (n : ℕ) := Fin n → Fin 4 → UnorderedPairGF8

structure Plan (n : ℕ) where
  H : SyndromeMatrix n
  Idx : Type
  [fin : Fintype Idx]
  shift : Idx → VecGF8 n
  pick : VecGF8 n → VecGF8 n → Idx

attribute [instance] Plan.fin

variable {n : ℕ} (p : Plan n)

abbrev PointA := (VecGF8 n × VecGF8 n × Mark n) × p.Idx
abbrev KeyW := Point n × p.Idx

def Enough (η : ℝ) (N : ℕ) : Prop :=
  n ≤ N ∧ Fintype.card p.Idx ≤ budget η N .J ∧
  2^(26*n) * Fintype.card p.Idx ≤ 2^(26*N) ∧
  2^(24*n) * Fintype.card p.Idx ≤ 2^(24*N)

lemma cardPoint (n : ℕ) : Fintype.card (Point n) = 2^(24*n) := by
  rw [Fintype.card_prod, card_vecGF8, ← pow_add]; congr 1; ring

lemma cardPairs (n : ℕ) : Fintype.card (Pairs n) ≤ 2^(21*n) := by
  rw [Fintype.card_fun, Fintype.card_fin, pow_mul]
  exact Nat.pow_le_pow_left card_four_unorderedPairs_le _

lemma cardA : Fintype.card (PointA p) = 2^(26*n) * Fintype.card p.Idx := by
  have a : Fintype.card (Mark n) = 2^(2*n) := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, card_vecGF8, a,
    ← pow_add, ← pow_add, show 12*n+(12*n+2*n) = 26*n by ring]

lemma cardW : Fintype.card (KeyW p) = 2^(24*n) * Fintype.card p.Idx := by
  rw [Fintype.card_prod, cardPoint]

def d (c : Point n) (x y : VecGF8 n) := c.1 + x + y
def e (c : Point n) (x y : VecGF8 n) := c.2 + vecMul x y
def betaAt (c : Point n) (x : VecGF8 n) := vecMul c.1 x + c.2
def pointRead (z v u : VecGF8 n) := v + vecMul z z + vecMul u z

def makeA (c : Point n) (x : VecGF8 n) (j : p.Idx) : PointA p :=
  let a := x + p.shift j
  ((a, betaAt c a, p.H.mulVec (Function.uncurry c.1)), j)

def makeB (c : Point n) (y : VecGF8 n) : Point n := (y,betaAt c y)

def makeW (c : Point n) (x y : VecGF8 n) (k : Point n) : KeyW p :=
  let j := p.pick x y
  let a := x + p.shift j
  (k + (d c a y, e c a y), j)

def move (x y : VecGF8 n) := x + p.shift (p.pick x y)

def good (x y : VecGF8 n) := syndromeGoodOn p.H (coincidenceSet (move p x y) y)

def primary (a : PointA p) (b : Point n) : Point n × Point n :=
  let q := decodeT_field p.H a.1 b
  (q.1, q.2.1 - p.shift a.2, q.2.2)

lemma primary_ok (c : Point n) (x y : VecGF8 n) (g : good p x y) :
    primary p (makeA p c x (p.pick x y)) (makeB c y) = (c,x,y) := by
  dsimp only [primary, makeA, makeB, betaAt]
  simp only [decodeT_field_exact p.H c.1 c.2 (x + p.shift (p.pick x y)) y g, add_sub_cancel_right]

def keyA (w : KeyW p) (a : PointA p) (u : VecGF8 n) : Point n :=
  w.1 - (u,pointRead a.1.1 a.1.2.1 u)

def keyB (w : KeyW p) (b : Point n) (u : VecGF8 n) : Point n :=
  w.1 - (u,pointRead b.1 b.2 u)

def keyC (w : KeyW p) (c : Point n) (v : Pairs n) : Point n :=
  w.1 - (c.1 + unpackPairSum v, c.2 + unpackPairMul v)

variable (c : Point n) (x y : VecGF8 n) (k : Point n)

lemma readX : pointRead x (betaAt c x) (d c x y) = e c x y := by
  funext i
  exact gf8_recover_e_from_point _ _ _ _ (gf8_quad_at_x (c.1 i) (c.2 i) (x i) (y i))

lemma readY : pointRead y (betaAt c y) (d c x y) = e c x y := by
  funext i
  exact gf8_recover_e_from_point _ _ _ _ (gf8_quad_at_y (c.1 i) (c.2 i) (x i) (y i))

lemma keyA_ok : keyA p (makeW p c x y k) (makeA p c x (p.pick x y))
    (d c (move p x y) y) = k := by
  dsimp only [keyA,makeW,makeA,move]
  rw [readX, add_sub_cancel_right]

lemma keyB_ok : keyB p (makeW p c x y k) (makeB c y) (d c (move p x y) y) = k := by
  dsimp only [keyB,makeW,makeB,move]
  rw [readY, add_sub_cancel_right]

lemma keyC_ok : keyC p (makeW p c x y k) c (packPairs (move p x y) y) = k := by
  dsimp only [keyC,makeW,move,d,e]
  rw [unpackPairSum_pack,unpackPairMul_pack,add_assoc,add_sub_cancel_right]

def recoverC (w : KeyW p) (x y : VecGF8 n) (k : Point n) : Point n :=
  let a := x + p.shift w.2
  let q := w.1 - k
  (q.1 - y - a, q.2 - vecMul a y)

def recoverX (w : KeyW p) (c : Point n) (y : VecGF8 n) (k : Point n) : VecGF8 n :=
  (w.1 - k).1 - y - c.1 - p.shift w.2

def recoverY (w : KeyW p) (c : Point n) (x : VecGF8 n) (k : Point n) : VecGF8 n :=
  (w.1 - k).1 - (c.1 + (x + p.shift w.2))

lemma recoverC_ok : recoverC p (makeW p c x y k) x y k = c := by
  simp only [recoverC, makeW, add_sub_cancel_left, d, e, add_sub_cancel_right]

lemma recoverX_ok : recoverX p (makeW p c x y k) c y k = x := by
  simp only [recoverX, makeW, add_sub_cancel_left, d, add_sub_cancel_right]

lemma recoverY_ok : recoverY p (makeW p c x y k) c x k = y := by
  simp only [recoverY, makeW, add_sub_cancel_left, d]

end TwoUnicast.Field
