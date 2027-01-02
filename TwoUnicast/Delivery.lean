module

public import TwoUnicast.Encoder

@[expose] public section
noncomputable section
namespace TwoUnicast.Field
open SpecDefs Syndrome
open scoped Classical

variable {n N : ℕ} {η : ℝ} (p : Plan n) (m : InputPair n)
  (h : good p (sX m) (sY m))

lemma trueKey : sFK p m = sK m + sQB m + sQC m := by
  unfold sFK sW sA sU sJ
  rw [keyA_ok]

include h in
lemma truePoints : sFC p m = sC m + sPC m ∧ sFX p m = sX m + sPX m ∧
    sFY p m = sY m + sPY m := by
  unfold sFC sFX sFY sA sB sJ
  rw [primary_ok _ _ _ _ h]
  exact ⟨rfl,rfl,rfl⟩

include h in
lemma commonC : sZC p m = sC m + sEC m := by
  unfold sZC
  rw [(truePoints p m h).1]
  rw [add_sub_cancel_right]

include h in
lemma commonX : sZX p m = sX m + sEX m := by
  unfold sZX
  rw [(truePoints p m h).2.1]
  rw [add_sub_cancel_right]

include h in
lemma commonY : sZY p m = sY m + sEY m := by
  unfold sZY
  rw [(truePoints p m h).2.2]
  rw [add_sub_cancel_right]

lemma commonK : sZK p m = sK m + sEK m := by
  unfold sZK
  rw [trueKey]
  rw [add_sub_cancel_right, add_sub_cancel_right]

include h in
lemma commonPC : sZPC p m = sPC m + sEPC m := by
  unfold sZPC
  rw [(truePoints p m h).1]
  unfold sW
  rw [recoverC_ok, add_sub_cancel_left]

include h in
lemma commonPX : sZPX p m = sPX m + sEPX m := by
  unfold sZPX
  rw [(truePoints p m h).2.1]
  unfold sW
  rw [recoverX_ok, add_sub_cancel_left]

include h in
lemma commonPY : sZPY p m = sPY m + sEPY m := by
  unfold sZPY
  rw [(truePoints p m h).2.2]
  unfold sW
  rw [recoverY_ok, add_sub_cancel_left]

lemma commonQB : sZQB p m = sQB m + sEQB m := by
  unfold sZQB
  rw [trueKey]
  unfold sW sB sU
  rw [keyB_ok, add_sub_cancel_right, add_sub_cancel_left]

lemma commonQC : sZQC p m = sQC m + sEQC m := by
  unfold sZQC
  rw [trueKey]
  unfold sW sV
  rw [keyC_ok]
  abel

include h in
lemma rightLeft : decodeLeft p m = m.1 := by
  unfold decodeLeft sIC sIX sTY sTK sTPC sTPX sIPY sIQB sIQC
  rw [commonX p m h,
    commonY p m h,
    commonC p m h,
    commonK p m,
    commonPC p m h,
    commonPX p m h,
    commonPY p m h,
    commonQB p m,
    commonQC p m]
  simp only [add_sub_cancel_left, add_sub_cancel_right]
  rfl

include h in
lemma rightRight : decodeRight p m = m.2 := by
  unfold decodeRight sTC sTX sIY sIK sIPC sIPX sTPY sTQB sTQC
  rw [commonX p m h,
    commonY p m h,
    commonC p m h,
    commonK p m,
    commonPC p m h,
    commonPX p m h,
    commonPY p m h,
    commonQB p m,
    commonQC p m]
  simp only [add_sub_cancel_left, add_sub_cancel_right]
  rfl


def plain (H : SyndromeMatrix n) : Plan n where
  H := H
  Idx := Unit
  shift _ := 0
  pick _ _ := ()

lemma plainFits (H : SyndromeMatrix n) : Enough (plain H) 0 n := by
  have eq : Fintype.card (plain H).Idx = 1 := by
    change Fintype.card Unit = 1
    decide
  simp [Enough,eq,budget]

/-- The remaining sixteen slots have constant multiplicity over X,Y. -/
abbrev Other (n : ℕ) := (VecGF8 n × Rest n) × VecGF8 n × Rest n

def splitXY (n : ℕ) : InputPair n ≃ (VecGF8 n × VecGF8 n) × Other n where
  toFun m := ((m.1.1,m.2.2.1),m.1.2,m.2.1,m.2.2.2)
  invFun v := ((v.1.1,v.2.1),v.2.2.1,v.1.2,v.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

lemma failureRate (H : SyndromeMatrix n) : err (build (plain H) (plainFits H)) ≤
    syndromeFailFrac H := by
  let code := build (plain H) (plainFits H)
  let bad := Finset.univ.filter (fun z : VecGF8 n × VecGF8 n =>
    ¬ syndromeGoodOn H (coincidenceSet z.1 z.2))
  let F := Finset.univ.filter (failed code)
  have hit : ∀ m ∈ F, splitXY n m ∈ bad ×ˢ (Finset.univ : Finset (Other n)) := by
    intro m hm
    have u : failed code m := (Finset.mem_filter.mp hm).2
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,Finset.mem_univ _⟩
    intro e
    have ok : good (plain H) (sX m) (sY m) := by
      simp only [good, move, plain, add_zero]
      exact e
    exact u ⟨rightLeft _ _ ok,rightRight _ _ ok⟩
  have ineq := Finset.card_le_card_of_injOn (splitXY n) hit (splitXY n).injective.injOn
  rw [Finset.card_product, Finset.card_univ] at ineq
  have rhs : syndromeFailFrac H = (bad.card : ℝ) / Fintype.card (VecGF8 n × VecGF8 n) := by
    simp [syndromeFailFrac,bad,VecGF8]
    congr 1
    ext q
    simp
  rw [rhs]
  change (F.card : ℝ) / (Fintype.card (code.L × code.R) : ℝ) ≤ _
  change (F.card : ℝ) / (Fintype.card (InputPair n) : ℝ) ≤
      (bad.card : ℝ) / Fintype.card (VecGF8 n × VecGF8 n)
  rw [Fintype.card_congr (splitXY n), Fintype.card_prod, Nat.cast_mul]
  have h₁ : 0 < (Fintype.card (Other n) : ℝ) := by positivity
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr ineq) (by positivity : (0 : ℝ) ≤
      (Fintype.card (VecGF8 n × VecGF8 n) : ℝ) * Fintype.card (Other n))).trans
  rw [Nat.cast_mul, mul_div_mul_right _ _ h₁.ne']

theorem plainBlock (n : ℕ) (hn : 0 < n) :
    ∃ c : Block 0 n, Fintype.card c.L = 2^(168*n) ∧ Fintype.card c.R = 2^(168*n) ∧
      err c ≤ (2:ℝ)^(-(n:ℝ)/27) := by
  obtain ⟨H,hH⟩ := lemSyndromeExistence_proof n hn
  exact ⟨build (plain H) (plainFits H),msgSize n,msgSize n,(failureRate H).trans hH⟩

lemma enoughNine (h : 9 ≤ η * ((n+1 : ℕ) : ℝ))
    (p : Plan n) (hj : Fintype.card p.Idx = 512) : Enough p η (n+1) := by
  refine ⟨Nat.le_succ _, ?_, ?_, ?_⟩
  · rw [hj,budget,ite_eq_left rfl]
    apply Nat.le_floor
    calc (512 : ℝ) = (2:ℝ)^(9:ℝ) := by norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) h
  · rw [hj,mul_add,mul_one,pow_add]
    exact Nat.mul_le_mul_left _ (by decide)
  · rw [hj,mul_add,mul_one,pow_add]
    exact Nat.mul_le_mul_left _ (by decide)

theorem augmentedBlock (η : ℝ) (n : ℕ) (hn : 0 < n)
    (h : 9 ≤ η * ((n+1 : ℕ) : ℝ)) :
    ∃ c : Block η (n+1), Fintype.card c.L = 2^(168*n) ∧ Fintype.card c.R = 2^(168*n) ∧
      Fits (c.net.v .J) 512 ∧ exactCode c := by
  obtain ⟨H,hH⟩ := lemSyndromeExistence_proof n hn
  obtain ⟨T,hT⟩ := exists_shift_cover (Fin 512) (by simp) hn H hH
  let P : Plan n := ⟨H, Fin 512,T,fun x y => Classical.choose (hT (x+y))⟩
  have sz : Fintype.card P.Idx = 512 := Fintype.card_fin 512
  have ok (x y) : good P x y := by
    rw [good,coincidenceSet_eq_zeroSet,move, add_right_comm]
    exact Classical.choose_spec (hT (x+y))
  refine ⟨build P (enoughNine h P sz), msgSize n, msgSize n,via (sJ P) sz.le,?_⟩
  intro m
  exact ⟨rightLeft P m (ok _ _), rightRight P m (ok _ _)⟩

end TwoUnicast.Field
