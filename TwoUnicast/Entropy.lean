module

public import TwoUnicast.SpecDefs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace TwoUnicast
open SpecDefs
open scoped Classical

variable {Ω Γ A : Type}

lemma dep {X Y : Var Ω} : X ≤ Y ↔ ∀ ⦃a b⦄, same Y a b → same X a b := Iff.rfl
lemma sameObs {f : Ω → A} {a b : Ω} : same (obs f) a b ↔ f a = f b := Iff.rfl
lemma sumDiv (s : Finset Ω) (f : Ω → ℝ) (a : ℝ) :
    (∑ x ∈ s, f x) / a = ∑ x ∈ s, f x / a := by simp only [div_eq_mul_inv, Finset.sum_mul]
lemma joinSame {X Y : Var Ω} {a b : Ω} :
    same (X ⊔ Y) a b ↔ same X a b ∧ same Y a b := Iff.rfl
lemma pull_mono (f : Γ → Ω) {X Y : Var Ω} (h : X ≤ Y) : pull f X ≤ pull f Y :=
  dep.mpr fun _ _ e => dep.mp h e
lemma pull_sup (f : Γ → Ω) (X Y : Var Ω) :
    pull f (X ⊔ Y) = pull f X ⊔ pull f Y := rfl
lemma sameRefl (X : Var Ω) (x : Ω) : same X x x := (OrderDual.ofDual X).refl' _
lemma sameSym {X : Var Ω} {x y : Ω} (h : same X x y) : same X y x :=
  (OrderDual.ofDual X).symm' h
lemma sameTr {X : Var Ω} {x y z : Ω} (h : same X x y) (k : same X y z) : same X x z :=
  (OrderDual.ofDual X).trans' h k

/-- Finite probability space on its support. -/
structure Law (Ω : Type) [Fintype Ω] where
  p : Ω → ℝ
  pos : ∀ x, 0 < p x
  total : ∑ x, p x = 1

namespace Law

/-- Each atom of the uniform law has positive mass. -/
theorem uniform_pos (A : Type) [Fintype A] [Nonempty A] : 0 < (Fintype.card A : ℝ)⁻¹ := by positivity

/-- The uniform masses sum to one. -/
theorem uniform_total (A : Type) [Fintype A] [Nonempty A] :
    ∑ _ : A, (Fintype.card A : ℝ)⁻¹ = 1 := by simp

def uniform (A : Type) [Fintype A] [Nonempty A] : Law A where
  p _ := (Fintype.card A : ℝ)⁻¹
  pos _ := uniform_pos A
  total := uniform_total A

variable [Fintype Ω] [Fintype Γ] [Fintype A]
variable (P : Law Ω)
def mass (X : Var Ω) (x : Ω) : ℝ :=
  ∑ y, if same X x y then P.p y else 0

def H (X : Var Ω) : ℝ := ∑ x, P.p x * (-Real.logb ((2 : ℕ) : ℝ) (P.mass X x))

lemma mass_pos (X : Var Ω) (x : Ω) : 0 < P.mass X x := by
  apply Finset.sum_pos'
  · intro y _
    exact ite_nonneg (P.pos y).le le_rfl
  · exact ⟨x, Finset.mem_univ _, by rw [ite_eq_left (sameRefl X x)]; exact P.pos x⟩

lemma mass_eq {X : Var Ω} {x y : Ω} (h : same X x y) : P.mass X x = P.mass X y := by
  apply Finset.sum_congr rfl
  intro z _
  simp only [show same X x z ↔ same X y z from ⟨sameTr (sameSym h), sameTr h⟩]

lemma mono {X Y : Var Ω} (h : X ≤ Y) : P.H X ≤ P.H Y := by
  apply Finset.sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (P.pos x).le
  apply neg_le_neg
  apply Real.logb_le_logb_of_le (by norm_num) (P.mass_pos Y x)
  apply Finset.sum_le_sum
  intro y _
  by_cases e : same Y x y
  · simp only [e, dep.mp h e, ite_true, le_refl]
  · rw [ite_eq_right e]
    exact ite_nonneg (P.pos _).le le_rfl

lemma H_bot : P.H ⊥ = 0 := by
  have eq : ∀ x, P.mass ⊥ x = 1 := by
    intro x
    simp only [mass, show ∀ y, same (⊥ : Var Ω) x y from fun _ => trivial, ite_true, P.total]
  simp [H, eq, Nat.cast_ofNat]

lemma entropy_const {X : Var Ω} (c : ℝ) (h : ∀ x, P.mass X x = c) :
    P.H X = -Real.logb 2 c := by
  simp only [H, h, ← Finset.sum_mul, P.total, one_mul, Nat.cast_ofNat]

lemma H_full [Nonempty Ω] : (uniform Ω).H (obs id) = Real.logb 2 (Fintype.card Ω) := by
  rw [entropy_const _ (Fintype.card Ω : ℝ)⁻¹, Real.logb_inv, neg_neg]
  intro x
  simp [mass, sameObs, uniform]

omit [Fintype A] in
lemma class_bound (f : Ω → A) (Y : Var A) (y : A) :
    (∑ x, if same Y (f x) y then P.p x / P.mass (pull f Y) x else 0) ≤ 1 := by
  by_cases h : ∃ x, same Y (f x) y
  · obtain ⟨a,ha⟩ := h
    let X := pull f Y
    calc
      _ = P.mass X a / P.mass X a := by
        conv_rhs => lhs; unfold mass
        rw [sumDiv]
        apply Finset.sum_congr rfl
        intro x _
        have iff : same Y (f x) y ↔ same Y (f a) (f x) :=
          ⟨fun e => sameTr ha (sameSym e), fun e => sameTr (sameSym e) ha⟩
        by_cases e : same X a x
        · rw [ite_eq_left (iff.mpr e), ite_eq_left e, P.mass_eq e]
        · rw [ite_eq_right (mt iff.mp e), ite_eq_right e, zero_div]
      _ ≤ 1 := (div_self (P.mass_pos X a).ne').le
  · push Not at h
    simp [h]

/-- The expected length assigned by another law bounds entropy.
The second law may have support outside the image. -/
lemma cross (Q : Law Γ) (f : Ω → Γ) (Y : Var Γ) :
    P.H (pull f Y) ≤ ∑ x, P.p x * (-Real.logb 2 (Q.mass Y (f x))) := by
  let X := pull f Y
  have hsum : (∑ x, P.p x * (Q.mass Y (f x) / P.mass X x)) ≤ 1 := by
    calc
      _ = ∑ y, Q.p y * (∑ x, if same Y (f x) y then P.p x / P.mass X x else 0) := by
        simp only [mass, sumDiv, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro y _
        apply Finset.sum_congr rfl
        intro x _
        split <;> ring
      _ ≤ ∑ y, Q.p y := Finset.sum_le_sum fun y _ =>
        mul_le_of_le_one_right (Q.pos y).le (P.class_bound f Y y)
      _ = 1 := Q.total
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply le_of_sub_nonpos
  unfold H
  simp only [Nat.cast_ofNat]
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ x, (P.p x * (Q.mass Y (f x) / P.mass X x) - P.p x) / Real.log 2 := by
      apply Finset.sum_le_sum
      intro x _
      have h := Real.log_le_sub_one_of_pos (div_pos (Q.mass_pos Y (f x)) (P.mass_pos X x))
      rw [Real.log_div (Q.mass_pos _ _).ne' (P.mass_pos _ _).ne'] at h
      have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (P.pos x).le) hlog.le
      change P.p x * (-Real.logb 2 (P.mass X x)) - _ ≤ _
      unfold Real.logb
      convert hh using 1 <;> ring
    _ ≤ 0 := by
      rw [← sumDiv, Finset.sum_sub_distrib, P.total]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsum) hlog.le

omit [Fintype Γ] in
lemma H_obs [Nonempty Ω] (f : Ω → A) : P.H (obs f) ≤ Real.logb 2 (Fintype.card A) := by
  let : Nonempty A := Nonempty.map f inferInstance
  have h := P.cross (uniform A) f (obs id)
  have hm : ∀ x, (uniform A).mass (obs id) x = (Fintype.card A : ℝ)⁻¹ := by
    intro x
    simp [mass, sameObs, uniform]
  simp only [hm, Real.logb_inv, neg_neg, ← Finset.sum_mul, P.total, one_mul] at h
  exact h

lemma cap [Nonempty Ω] {X : Var Ω} {k : ℕ} (h : Fits X (2^k)) : P.H X ≤ (k : ℝ) := by
  obtain ⟨B,inst,f,rfl,hf⟩ := h
  let : Nonempty B := Nonempty.map f inferInstance
  have hb : (Fintype.card B : ℝ) ≤ (2 : ℝ)^k := by exact_mod_cast hf
  apply (P.H_obs f).trans
  apply (Real.logb_le_logb_of_le (by norm_num) (by positivity) hb).trans
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

end Law
end TwoUnicast
