module

public import TwoUnicast.Entropy

@[expose] public section
noncomputable section
namespace TwoUnicast.Law
open SpecDefs
open scoped Classical

variable {Ω : Type} [Fintype Ω] (P : Law Ω) (Z : Var Ω)

/-- Retain the old value of Z while redrawing two samples independently. -/
abbrev PairSpace {Ω : Type} (Z : Var Ω) := {u : Ω × Ω // same Z u.1 u.2}

def fstC {Ω : Type} (Z : Var Ω) (a : PairSpace Z) : Ω := a.val.1
def sndC {Ω : Type} (Z : Var Ω) (a : PairSpace Z) : Ω := a.val.2

def weight (a : Ω × Ω) : ℝ := P.p a.1 * P.p a.2 / P.mass Z a.1

lemma expand (F : Ω × Ω → ℝ) :
    (∑ a : PairSpace Z, F a.val) = ∑ x, ∑ y, if same Z x y then F (x,y) else 0 := by
  rw [← Finset.sum_subtype (Finset.univ.filter (fun a : Ω × Ω => same Z a.1 a.2))
      (by simp) F, Finset.sum_filter, Fintype.sum_prod_type]

lemma sum_left (F : Ω → ℝ) :
    (∑ a : PairSpace Z, P.weight Z a.val * F (fstC Z a)) = ∑ x, P.p x * F x := by
  unfold fstC
  rw [expand Z (fun a => P.weight Z a * F a.1)]
  apply Finset.sum_congr rfl
  intro x _
  calc
    _ = (P.p x * P.mass Z x / P.mass Z x) * F x := by
      conv_rhs => lhs; lhs; rhs; unfold mass
      rw [Finset.mul_sum, sumDiv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro y _
      unfold weight
      split <;> simp
    _ = _ := by rw [mul_div_cancel_right₀ _ (P.mass_pos _ _).ne']

lemma sum_right (F : Ω → ℝ) :
    (∑ a : PairSpace Z, P.weight Z a.val * F (sndC Z a)) = ∑ x, P.p x * F x := by
  rw [← P.sum_left Z F]
  unfold fstC sndC
  rw [expand Z (fun a => P.weight Z a * F a.1),
    expand Z (fun a => P.weight Z a * F a.2), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : same Z x y
  · simp only [h, sameSym h, ite_true, weight, P.mass_eq h, mul_comm (P.p y)]
  · rw [ite_eq_right (mt sameSym h), ite_eq_right h]

def fork : Law (PairSpace Z) where
  p a := P.weight Z a.val
  pos _ := div_pos (mul_pos (P.pos _) (P.pos _)) (P.mass_pos _ _)
  total := by simpa [P.total] using P.sum_left Z (fun _ => 1)

omit [Fintype Ω] in
lemma common : pull (fstC Z) Z = pull (sndC Z) Z := by
  apply le_antisymm
  · apply dep.mpr
    intro a b h
    change same Z (fstC Z a) (fstC Z b)
    exact sameTr a.property (sameTr h (sameSym b.property))
  · apply dep.mpr
    intro a b h
    change same Z (sndC Z a) (sndC Z b)
    exact sameTr (sameSym a.property) (sameTr h b.property)

lemma marginal {f : PairSpace Z → Ω}
    (hs : ∀ F : Ω → ℝ, (∑ a : PairSpace Z, P.weight Z a.val * F (f a)) = ∑ x, P.p x * F x)
    (X : Var Ω) : (P.fork Z).H (pull f X) = P.H X := by
  have hm : ∀ a, (P.fork Z).mass (pull f X) a = P.mass X (f a) := by
    intro a
    have h := hs (fun x => if same X (f a) x then 1 else 0)
    simpa only [mass, fork, show ∀ b, same (pull f X) a b ↔ same X (f a) (f b) from
      fun _ => Iff.rfl, mul_ite, mul_one, mul_zero] using h
  simp only [H, hm]
  exact hs (fun x => -Real.logb 2 (P.mass X x))

lemma first (X : Var Ω) : (P.fork Z).H (pull (fstC Z) X) = P.H X :=
  P.marginal Z (P.sum_left Z) X
lemma second (X : Var Ω) : (P.fork Z).H (pull (sndC Z) X) = P.H X :=
  P.marginal Z (P.sum_right Z) X

variable {Z} {X Y : Var Ω}

lemma factor (hx : Z ≤ X) (hy : Z ≤ Y) (a : PairSpace Z) :
    (P.fork Z).mass (pull (fstC Z) X ⊔ pull (sndC Z) Y) a =
      P.mass X (fstC Z a) * P.mass Y (sndC Z a) / P.mass Z (fstC Z a) := by
  let x := fstC Z a
  let y := sndC Z a
  let F (u : Ω × Ω) := if same X x u.1 ∧ same Y y u.2 then P.weight Z u else 0
  have aux : (P.fork Z).mass (pull (fstC Z) X ⊔ pull (sndC Z) Y) a =
      ∑ b : PairSpace Z, F b.val := by
    apply Finset.sum_congr rfl
    intro b _
    simp only [F, joinSame, show same (pull (fstC Z) X) a b ↔ same X x b.val.1 from Iff.rfl,
      show same (pull (sndC Z) Y) a b ↔ same Y y b.val.2 from Iff.rfl, fork]
  rw [aux, expand]
  change _ = P.mass X x * P.mass Y y / P.mass Z x
  conv_rhs => lhs; unfold mass
  rw [Finset.sum_mul, sumDiv]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum, sumDiv]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hu : same X x u
  · by_cases hv : same Y y v
    · have h := dep.mp hx hu
      have hz : same Z u v := sameTr (sameSym h) (sameTr a.property (dep.mp hy hv))
      simp only [F, weight, hu, hv, hz, P.mass_eq h, and_self, ite_true]
    · simp [F, hv]
  · simp [F, hu]

lemma copyH (hx : Z ≤ X) (hy : Z ≤ Y) :
    (P.fork Z).H (pull (fstC Z) X ⊔ pull (sndC Z) Y) = P.H X + P.H Y - P.H Z := by
  simp only [H, Nat.cast_ofNat, P.factor hx hy, Real.logb_div (mul_pos (P.mass_pos _ _) (P.mass_pos _ _)).ne'
    (P.mass_pos _ _).ne', Real.logb_mul (P.mass_pos _ _).ne' (P.mass_pos _ _).ne']
  rw [← P.sum_left Z (fun x => -Real.logb 2 (P.mass X x)),
      ← P.sum_right Z (fun x => -Real.logb 2 (P.mass Y x)),
      ← P.sum_left Z (fun x => -Real.logb 2 (P.mass Z x)),
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  dsimp only [fork]
  ring

/-- Evaluate the comparison law on the diagonal. This proves the
submodular inequality, including when the original support has holes. -/
lemma submod (hx : Z ≤ X) (hy : Z ≤ Y) :
    P.H (X ⊔ Y) + P.H Z ≤ P.H X + P.H Y := by
  let f : Ω → PairSpace Z := fun x => ⟨(x,x), sameRefl Z x⟩
  apply le_sub_iff_add_le.mp
  apply (P.cross (P.fork Z) f (pull (fstC Z) X ⊔ pull (sndC Z) Y)).trans
  simp only [H, Nat.cast_ofNat, P.factor hx hy, Real.logb_div (mul_pos (P.mass_pos _ _) (P.mass_pos _ _)).ne'
    (P.mass_pos _ _).ne', Real.logb_mul (P.mass_pos _ _).ne' (P.mass_pos _ _).ne',
    f, fstC, sndC]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro x _
  exact le_of_eq (by ring)

lemma shannon {T : Var Ω} (h : T ≤ X ⊔ Y) (hx : Z ≤ X) (hy : Z ≤ Y) :
    P.H T + P.H Z ≤ P.H X + P.H Y :=
  (add_le_add_left (P.mono h) _).trans (P.submod hx hy)

lemma split {T : Var Ω} (h : T ≤ X ⊔ Y) : P.H T ≤ P.H X + P.H Y := by
  simpa only [H_bot, add_zero] using P.shannon h bot_le bot_le

end TwoUnicast.Law
