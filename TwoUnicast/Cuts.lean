module

public import TwoUnicast.Single
public import TwoUnicast.Graph

@[expose] public section
noncomputable section
namespace TwoUnicast.Cuts
open SpecDefs
open scoped Classical

variable {η : ℝ} {n : ℕ} {Ω : Type}

lemma merge {X Y : Var Ω} {s t : ℕ} (a : Fits X (2^s)) (b : Fits Y (2^t)) :
    Fits (X ⊔ Y) (2^(s+t)) := by
  obtain ⟨A,i,f,rfl,ha⟩ := a
  obtain ⟨B,j,g,rfl,hb⟩ := b
  refine ⟨A × B,inferInstance,fun x => (f x,g x),?_,?_⟩
  · exact le_antisymm (dep.mpr fun _ _ e => joinSame.mpr
      ⟨sameObs.mpr (congrArg Prod.fst (sameObs.mp e)),sameObs.mpr (congrArg Prod.snd (sameObs.mp e))⟩)
      (dep.mpr fun _ _ e => sameObs.mpr (Prod.ext (joinSame.mp e).1 (joinSame.mp e).2))
  · rw [Fintype.card_prod,pow_add]
    exact Nat.mul_le_mul ha hb

variable (c : Block η n)
lemma fitsSink (s : List Wire) (h : Wire.J ∉ s) :
    Fits (pack c.net.v s) (2^((s.map width).sum * n)) := by
  induction s with
  | nil =>
    refine ⟨Unit,inferInstance,fun _ => (),?_,by simp⟩
    exact le_antisymm bot_le (dep.mpr fun _ _ _ => rfl)
  | cons a t ih =>
    have ne : a ≠ .J := fun e => h (e ▸ List.mem_cons_self)
    have hw := c.net.size a
    rw [budget,ite_eq_right ne] at hw
    cases t with
    | nil => simpa only [pack,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using hw
    | cons b t =>
      rw [List.map_cons,List.sum_cons,add_mul]
      exact merge hw (ih (fun e => h (List.mem_cons_of_mem _ e)))

def successes := Finset.univ.filter fun m => ¬ failed c m

lemma successful (m : ↥(successes c)) : c.left m.val = m.val.1 ∧ c.right m.val = m.val.2 :=
  not_not.mp (Finset.mem_filter.mp m.property).2

lemma count : (1 - err c) * (Fintype.card c.L : ℝ) * Fintype.card c.R =
    (Fintype.card ↥(successes c) : ℝ) := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (failed c)
  rw [Finset.card_univ] at h
  have g : (Fintype.card (c.L × c.R) : ℝ) ≠ 0 := by positivity
  rw [mul_assoc, ← Nat.cast_mul, ← Fintype.card_prod, Fintype.card_coe]
  unfold err successes
  rw [sub_mul,one_mul,div_mul_cancel₀ _ g,sub_eq_iff_eq_add,add_comm]
  exact_mod_cast h.symm

lemma cutBounds : (1 - err c) * (Fintype.card c.L : ℝ) ≤ (2:ℝ)^(168*n) ∧
    (1 - err c) * (Fintype.card c.R : ℝ) ≤ (2:ℝ)^(168*n) := by
  constructor
  · have a := fitsSink c sinkL (by decide)
    rw [Graph.ports.2.2.1] at a
    obtain ⟨A,i,f,hf,ha⟩ := a
    have hin : Function.Injective (fun m : ↥(successes c) => (f m.val,m.val.2)) := by
      intro x y e
      have t : same (pack c.net.v sinkL) x.val y.val := hf.symm ▸ sameObs.mpr (congrArg Prod.fst e)
      have u : c.left x.val = c.left y.val := dep.mp c.dl t
      rw [(successful c x).1,(successful c y).1] at u
      exact Subtype.ext (Prod.ext u (Prod.mk.inj e).2)
    have hb := Fintype.card_le_of_injective _ hin
    rw [Fintype.card_prod] at hb
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < Fintype.card c.R by positivity)
    rw [count]
    exact_mod_cast hb.trans (Nat.mul_le_mul_right _ ha)
  · have a := fitsSink c sinkR (by decide)
    rw [Graph.ports.2.2.2] at a
    obtain ⟨A,i,f,hf,ha⟩ := a
    have hin : Function.Injective (fun m : ↥(successes c) => (f m.val,m.val.1)) := by
      intro x y e
      have t : same (pack c.net.v sinkR) x.val y.val := hf.symm ▸ sameObs.mpr (congrArg Prod.fst e)
      have u : c.right x.val = c.right y.val := dep.mp c.dr t
      rw [(successful c x).2,(successful c y).2] at u
      exact Subtype.ext (Prod.ext (Prod.mk.inj e).2 u)
    have hb := Fintype.card_le_of_injective _ hin
    rw [Fintype.card_prod] at hb
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < Fintype.card c.L by positivity)
    rw [mul_right_comm,count]
    exact_mod_cast hb.trans (Nat.mul_le_mul_right _ ha)

lemma noError : exactCode c ↔ err c = 0 := by
  have g : (Fintype.card (c.L × c.R) : ℝ) ≠ 0 := by positivity
  simp only [err,div_eq_zero_iff,g,or_false,Nat.cast_eq_zero,Finset.card_eq_zero,
    Finset.filter_eq_empty_iff,Finset.mem_univ,forall_const,failed,not_not,exactCode]
end TwoUnicast.Cuts
