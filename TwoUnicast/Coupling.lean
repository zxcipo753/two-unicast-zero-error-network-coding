module

public import TwoUnicast.Pair

@[expose] public section
noncomputable section
namespace TwoUnicast
open SpecDefs
open scoped Classical

namespace Law
variable {Γ Ω Λ : Type} [Fintype Γ] [Fintype Ω] [Fintype Λ]

/-- Equality of class probabilities. In particular, unused classes have zero mass.
The function f selects a representative of the observed class at each atom. -/
def Matches (P : Law Γ) (f : Γ → Ω) (Q : Law Ω) (X : Var Ω) : Prop :=
  ∀ x, (∑ a, if same X x (f a) then P.p a else 0) = Q.mass X x

def Preserves (R : Law Λ) (a : Λ → Γ) (P : Law Γ) : Prop :=
  ∀ F : Γ → ℝ, (∑ z, R.p z * F (a z)) = ∑ x, P.p x * F x

lemma Preserves.entropy {R : Law Λ} {a : Λ → Γ} {P : Law Γ} (h : R.Preserves a P)
    (X : Var Γ) : R.H (pull a X) = P.H X := by
  have hm (z) : R.mass (pull a X) z = P.mass X (a z) := by
    simpa only [mass, show ∀ b, same (pull a X) z b ↔ same X (a z) (a b) from
      fun _ => Iff.rfl, mul_ite, mul_one, mul_zero] using
      h (fun x => if same X (a z) x then 1 else 0)
  simp only [H, hm]
  exact h (fun x => -Real.logb 2 (P.mass X x))

lemma Preserves.matches {R : Law Λ} {a : Λ → Γ} {P : Law Γ} (h : R.Preserves a P)
    {f : Γ → Ω} {Q : Law Ω} {X : Var Ω} (e : P.Matches f Q X) :
    R.Matches (f ∘ a) Q X := by
  intro x
  rw [← e x]
  simpa only [Function.comp_apply, mul_ite, mul_one, mul_zero] using
    h (fun y => if same X x (f y) then 1 else 0)

/-- Attach a complete sample of Q to a coupled projection, conditional on
the selected class. Both the old law and the new marginal are exact. -/
lemma attach {P : Law Γ} {Q : Law Ω} {f : Γ → Ω} {X : Var Ω} (e : P.Matches f Q X) :
    ∃ (Ξ : Type) (_ : Fintype Ξ) (R : Law Ξ) (a : Ξ → Γ) (b : Ξ → Ω),
      R.Preserves a P ∧ R.Preserves b Q ∧ ∀ z, same X (f (a z)) (b z) := by
  let Ξ := {p : Γ × Ω // same X (f p.1) p.2}
  let a (z : Ξ) := z.val.1
  let b (z : Ξ) := z.val.2
  let w (p : Γ × Ω) := P.p p.1 * Q.p p.2 / Q.mass X (f p.1)
  have expandSum (F : Γ × Ω → ℝ) :
      (∑ z : Ξ, F z.val) = ∑ i, ∑ j, if same X (f i) j then F (i,j) else 0 := by
    rw [← Finset.sum_subtype (Finset.univ.filter (fun p : Γ × Ω => same X (f p.1) p.2))
      (by simp) F, Finset.sum_filter, Fintype.sum_prod_type]
  have left (F : Γ → ℝ) : (∑ z : Ξ, w z.val * F (a z)) = ∑ i, P.p i * F i := by
    rw [expandSum (fun p => w p * F p.1)]
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = P.p i * Q.mass X (f i) / Q.mass X (f i) * F i := by
        conv_rhs => lhs; lhs; rhs; unfold mass
        rw [Finset.mul_sum, sumDiv, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        unfold w
        split <;> simp
      _ = _ := by rw [mul_div_cancel_right₀ _ (Q.mass_pos _ _).ne']
  let R : Law Ξ := {
    p := fun z => w z.val
    pos := fun z => div_pos (mul_pos (P.pos _) (Q.pos _)) (Q.mass_pos _ _)
    total := by simpa [P.total] using left (fun _ => 1) }
  refine ⟨Ξ, inferInstance, R, a, b, left, ?_, fun z => z.property⟩
  intro F
  change (∑ z : Ξ, w z.val * F (b z)) = _
  rw [expandSum (fun p => w p * F p.2), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = Q.mass X j * Q.p j / Q.mass X j * F j := by
      conv_rhs => lhs; lhs; lhs; rw [← e j]
      rw [Finset.sum_mul, sumDiv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      by_cases d : same X (f i) j
      · simp only [w, d, sameSym d, ite_true, Q.mass_eq d]
      · rw [ite_eq_right d, ite_eq_right (mt sameSym d)]
        simp
    _ = _ := by rw [mul_comm (Q.mass X j), mul_div_cancel_right₀ _ (Q.mass_pos _ _).ne']

/-- The law of the two projections is unchanged by both completions.
The full source entropies now have their original values. -/
lemma completePair {P : Law Γ} {Q : Law Ω} {f : Γ → Ω} {S T M Y : Var Ω}
    (sp : Splices S T) (hm : M ≤ S) (hy : Y ≤ T)
    (m : P.Matches f Q M) (y : P.Matches f Q Y) :
    ∃ (Ξ : Type) (_ : Fintype Ξ) (R : Law Ξ) (g : Ξ → Ω),
      (∀ X ≤ M ⊔ Y, R.H (pull g X) = P.H (pull f X)) ∧
      R.H (pull g S) = Q.H S ∧ R.H (pull g T) = Q.H T := by
  obtain ⟨U,iu,A,a,b,ha,hb,eb⟩ := attach m
  obtain ⟨V,iv,R,d,t,hd,ht,et⟩ := attach (ha.matches y)
  obtain ⟨k,hk⟩ := sp
  let g (z : V) := k (b (d z)) (t z)
  have ls (z) : same S (g z) (b (d z)) := (hk _ _).1
  have rt (z) : same T (g z) (t z) := (hk _ _).2
  refine ⟨V,iv,R,g,?_,?_,?_⟩
  · intro X hx
    have e : pull g X = pull (f ∘ a ∘ d) X := by
      apply eqPull
      intro z
      exact dep.mp hx (joinSame.mpr ⟨sameTr (dep.mp hm (ls z)) (sameSym (eb (d z))),
        sameTr (dep.mp hy (rt z)) (sameSym (et z))⟩)
    rw [e]
    exact (hd.entropy (pull a (pull f X))).trans (ha.entropy _)
  · rw [eqPull (g := b ∘ d) (X := S) ls]
    exact (hd.entropy (pull b S)).trans (hb.entropy _)
  · rw [eqPull (g := t) (X := T) rt]
    exact ht.entropy _

end Law

namespace Net
open Law

/-- Lemma 2. The support and weights of the coupling are arbitrary.
Only the two projection marginals are specified. -/
theorem lemma2 : ∀ (n : ℕ) (c : Block 0 n), exactCode c →
    ∀ (Γ : Type) [Fintype Γ] (P : Law Γ) (f : Γ → c.L × c.R),
    P.Matches f (μ c) (v c .C ⊔ v c .X) → P.Matches f (μ c) (v c .Y) →
    P.cost (pull f (v c .C ⊔ v c .X)) (pull f (v c .A ⊔ v c .B)) ≤ delta c ∧
    P.cost (pull f (v c .Y)) (pull f (v c .A ⊔ v c .B)) ≤ delta c := by
  intro n c h Γ inst P f m y
  let M := v c .C ⊔ v c .X
  let Y := v c .Y
  let D := v c .A ⊔ v c .B
  have hm : M ≤ l c := sup_le (c.net.rule .C) (c.net.rule .X)
  have hy : Y ≤ r c := c.net.rule .Y
  have hd : D ≤ M ⊔ Y := abDep c
  have sp : Splices (l c) (r c) := pairSplice c.L c.R
  obtain ⟨Ξ,ix,R,g,hg,hs,ht⟩ := completePair sp hm hy m y
  have left := R.primary g sp hm hy hd (cutL c h)
  have right := R.primary g (reverse sp) hy hm (hd.trans (sup_comm M Y).le) (cutR c h)
  have bm : R.H (pull g M) ≤ 36 * n := by
    simpa only [pack, show ([Wire.C,.X].map width).sum = 36 by decide, Nat.cast_ofNat]
      using listBits c R g [.C,.X]
  have by' : R.H (pull g Y) ≤ 12 * n := by
    simpa only [pack, show ([Wire.Y].map width).sum = 12 by decide, Nat.cast_ofNat]
      using listBits c R g [.Y]
  have transfer (X : Var (c.L × c.R)) (hx : X ≤ M ⊔ Y) :
      P.cost (pull f X) (pull f D) = R.cost (pull g X) (pull g D) := by
    unfold cost
    rw [← pull_sup, ← pull_sup, hg _ (sup_le hx hd), hg D hd]
  rw [transfer M le_sup_left, transfer Y le_sup_right]
  constructor <;> linarith only [left,right,bm,by',hs,ht,sourceSum c]

end Net
end TwoUnicast
