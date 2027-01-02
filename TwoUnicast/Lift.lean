module

public import TwoUnicast.Charges

@[expose] public section
noncomputable section
namespace TwoUnicast.Law
open SpecDefs
open scoped Classical

variable {Ω Γ : Type} {S T M Y D : Var Ω}

def Splices (S T : Var Ω) : Prop :=
  ∃ k : Ω → Ω → Ω, ∀ a b, same S (k a b) a ∧ same T (k a b) b

lemma reverse (h : Splices S T) : Splices T S := by
  obtain ⟨k,hk⟩ := h
  exact ⟨fun x y => k y x, fun x y => (hk y x).symm⟩

lemma eqPull {f g : Γ → Ω} {X : Var Ω} (h : ∀ a, same X (f a) (g a)) :
    pull f X = pull g X := by
  apply le_antisymm
  · apply dep.mpr
    intro a b e
    change same X (f a) (f b)
    exact sameTr (h a) (sameTr e (sameSym (h b)))
  · apply dep.mpr
    intro a b e
    change same X (g a) (g b)
    exact sameTr (sameSym (h a)) (sameTr e (h b))

variable [Fintype Γ] (P : Law Γ)

/-- Replace the completion of Y by a fresh completion. Every variable
determined by the retained source and Y keeps its entire marginal. -/
lemma redraw (f : Γ → Ω) (sp : Splices S T) (hy : Y ≤ T) (B : Var Ω)
    (hb : B ≤ S ⊔ Y) (hby : Y ≤ B) :
    ∃ (Λ : Type) (_ : Fintype Λ) (Q : Law Λ) (g : Λ → Ω),
      (∀ X ≤ S ⊔ Y, Q.H (pull g X) = P.H (pull f X)) ∧
      Q.H (pull g T) = P.H (pull f T) ∧
      Q.H (pull g (B ⊔ T)) = P.H (pull f B) + P.H (pull f T) - P.H (pull f Y) := by
  obtain ⟨k,hk⟩ := sp
  let Z := pull f Y
  let a := fstC Z
  let b := sndC Z
  let g (z : PairSpace Z) := k (f (a z)) (f (b z))
  have l : ∀ X ≤ S ⊔ Y, pull g X = pull a (pull f X) := by
    intro X h
    apply eqPull (g := f ∘ a)
    intro z
    apply dep.mp h
    apply joinSame.mpr
    exact ⟨(hk _ _).1, sameTr (dep.mp hy (hk _ _).2) (sameSym z.property)⟩
  have r : pull g T = pull b (pull f T) :=
    eqPull (g := f ∘ b) fun z => (hk _ _).2
  refine ⟨PairSpace Z, inferInstance, P.fork Z, g, ?_, ?_, ?_⟩
  · intro X h
    rw [l X h]
    exact P.first _ _
  · rw [r]
    exact P.second _ _
  · rw [pull_sup, l B hb, r]
    exact P.copyH (pull_mono f hby) (pull_mono f hy)

/-- Lift any coupled projection law by redrawing both completions.
No constraint on the new pairing of the source messages is used. -/
lemma liftBoth (f : Γ → Ω) (sp : Splices S T) (hm : M ≤ S) (hy : Y ≤ T) :
    ∃ (Λ : Type) (_ : Fintype Λ) (Q : Law Λ) (g : Λ → Ω),
      (∀ X ≤ M ⊔ Y, Q.H (pull g X) = P.H (pull f X)) ∧
      Q.H (pull g (S ⊔ T)) = P.H (pull f (M ⊔ Y)) + P.H (pull f S) +
        P.H (pull f T) - P.H (pull f M) - P.H (pull f Y) := by
  obtain ⟨Λ,inst,Q,g,hg,ht,hj⟩ :=
    P.redraw f sp hy (M ⊔ Y) (sup_le_sup_right hm _) le_sup_right
  obtain ⟨Ξ,ins,R,h,hh,_,he⟩ :=
    Q.redraw g (reverse sp) hm (T ⊔ M) le_rfl le_sup_right
  refine ⟨Ξ,ins,R,h,?_,?_⟩
  · intro X hx
    rw [hh X (hx.trans (sup_le le_sup_right (hy.trans le_sup_left))),
      hg X (hx.trans (sup_le_sup_right hm _))]
  · have e : M ⊔ Y ⊔ T = T ⊔ M := by rw [sup_assoc, sup_eq_right.mpr hy, sup_comm]
    rw [e] at hj
    rw [show S ⊔ T = T ⊔ M ⊔ S by rw [sup_assoc, sup_eq_right.mpr hm, sup_comm], he, hj,
      hg S le_sup_left, hg M (hm.trans le_sup_left)]
    ring

/-- The cut inequality valid under *every* pairing, including the lift. -/
def Cut (S T M Y D : Var Ω) (b : ℝ) : Prop :=
  ∀ (Λ : Type) [Fintype Λ] (Q : Law Λ) (g : Λ → Ω),
    Q.H (pull g (S ⊔ T)) + Q.H (pull g (M ⊔ D)) ≤
      Q.H (pull g (M ⊔ Y)) + Q.H (pull g D) + b

omit [Fintype Γ] in
lemma cutOfRemainder {U V : Var Ω} {b : ℝ} (hm : M ≤ S)
    (hd : D ≤ M ⊔ Y) (ht : T ≤ V ⊔ Y) (hs : S ≤ U ⊔ (V ⊔ D))
    (size : ∀ (Λ : Type) [Fintype Λ] (Q : Law Λ) (g : Λ → Ω),
        Q.H (pull g U) + Q.H (pull g V) ≤ b) : Cut S T M Y D b := by
  intro Λ inst Q g
  let W := U ⊔ (V ⊔ D)
  have a : S ⊔ T ≤ (M ⊔ Y) ⊔ W := sup_le (hs.trans le_sup_right)
    (ht.trans (sup_le (le_sup_of_le_right (le_sup_of_le_right le_sup_left))
      (le_sup_of_le_left le_sup_right)))
  have c : M ⊔ D ≤ W := sup_le (hm.trans hs) (le_sup_of_le_right le_sup_right)
  have p := Q.shannon (X := pull g (M ⊔ Y)) (Y := pull g W) (Z := pull g (M ⊔ D))
    (pull_mono g a) (pull_mono g (sup_le le_sup_left hd)) (pull_mono g c)
  have q : Q.H (pull g W) ≤ Q.H (pull g U) + Q.H (pull g (V ⊔ D)) :=
    Q.split le_rfl
  have r : Q.H (pull g (V ⊔ D)) ≤ Q.H (pull g V) + Q.H (pull g D) := Q.split le_rfl
  linarith only [size Λ Q g,p,q,r]

lemma primary (f : Γ → Ω) (sp : Splices S T) (hm : M ≤ S) (hy : Y ≤ T)
    (hd : D ≤ M ⊔ Y) {b : ℝ} (h : Cut S T M Y D b) :
    P.cost (pull f M) (pull f D) ≤ b + P.H (pull f M) + P.H (pull f Y)
      - P.H (pull f S) - P.H (pull f T) := by
  obtain ⟨Λ,inst,Q,g,hg,hj⟩ := P.liftBoth f sp hm hy
  have u := h Λ Q g
  rw [hj, hg _ (sup_le le_sup_left hd), hg _ le_rfl, hg _ hd] at u
  unfold cost
  rw [← pull_sup]
  linarith only [u]

/-- Use both primary estimates *before* forgetting the original conditioning
variables. S and T are the sources, X=(C,X) and Y=Y in the paper. -/
lemma crossed {Ω : Type} [Fintype Ω] (P : Law Ω) {S T X Y A B C F : Var Ω}
    (sp : Splices S T) (hx : X ≤ S) (hy : Y ≤ T) (hc : C ≤ X)
    (ha : A ≤ X) (hb : B ≤ C ⊔ Y)
    {b δ : ℝ} (cl : Cut S T X Y (A ⊔ B) b) (cr : Cut T S Y X (A ⊔ B) b)
    (budget : b + P.H X + P.H Y - P.H S - P.H T ≤ δ) :
    P.H (X ⊔ F) + P.H (Y ⊔ (C ⊔ F)) ≤
      P.H (C ⊔ F) + P.H (A ⊔ F) + P.H (B ⊔ F) - P.H F + 2*δ := by
  let Z := C ⊔ F
  let a := fstC Z
  let d := sndC Z
  let Q := P.fork Z
  obtain ⟨k,hk⟩ := sp
  let f (z : PairSpace Z) := k (a z) (d z)
  have l : ∀ U ≤ S, pull f U = pull a U :=
    fun U hu => eqPull fun _ => dep.mp hu (hk _ _).1
  have r : ∀ U ≤ T, pull f U = pull d U :=
    fun U hu => eqPull fun _ => dep.mp hu (hk _ _).2
  have br : pull f B = pull d B := by
    apply eqPull
    intro z
    exact dep.mp hb (joinSame.mpr ⟨sameTr (dep.mp (hc.trans hx) (hk _ _).1)
      (dep.mp (show C ≤ Z from le_sup_left) z.property), dep.mp hy (hk _ _).2⟩)
  have hd : A ⊔ B ≤ X ⊔ Y :=
    sup_le (ha.trans le_sup_left) (hb.trans (sup_le_sup_right hc _))
  have u := Q.primary f (show Splices S T from ⟨k,hk⟩) hx hy hd cl
  have v := Q.primary f (reverse (show Splices S T from ⟨k,hk⟩)) hy hx
    (hd.trans (sup_comm X Y).le) cr
  have le : ∀ U, Q.H (pull a U) = P.H U := P.first Z
  have ri : ∀ U, Q.H (pull d U) = P.H U := P.second Z
  rw [pull_sup, br, l A (ha.trans hx), l X hx, r Y hy, l S le_rfl, r T le_rfl,
    le, ri, le S, ri T] at u v
  let O := pull a A ⊔ pull d B
  let W := (pull a A ⊔ pull a F) ⊔ (pull d B ⊔ pull d F)
  have eqF : pull a F = pull d F :=
    eqPull fun z => dep.mp (show F ≤ Z from le_sup_right) z.property
  have hO : O ≤ W := sup_le_sup le_sup_left le_sup_left
  have hF : pull a F ≤ W := le_sup_of_le_left le_sup_right
  have hC : pull d C ≤ pull a X := by
    rw [show pull d C = pull a C from eqPull fun z =>
      sameSym (dep.mp (show C ≤ Z from le_sup_left) z.property)]
    exact pull_mono a hc
  have sub := Q.submod (X := pull a (A ⊔ F)) (Y := pull d (B ⊔ F))
    (pull_mono a (show F ≤ A ⊔ F from le_sup_right))
    (eqF.le.trans (pull_mono d (show F ≤ B ⊔ F from le_sup_right)))
  rw [le, ri, le] at sub
  have sub' : Q.H W + P.H F ≤ P.H (A ⊔ F) + P.H (B ⊔ F) := sub
  have e : pull a (X ⊔ F) ⊔ pull d (Y ⊔ Z) ≤
      pull a X ⊔ (pull d Y ⊔ W) := by
    exact sup_le (sup_le le_sup_left (le_sup_of_le_right (le_sup_of_le_right hF)))
      (sup_le (le_sup_of_le_right le_sup_left) (sup_le (hC.trans le_sup_left)
        (le_sup_of_le_right (le_sup_of_le_right (eqF.ge.trans hF)))))
  have cop : Q.H (pull a (X ⊔ F) ⊔ pull d (Y ⊔ Z)) =
      P.H (X ⊔ F) + P.H (Y ⊔ Z) - P.H Z :=
    P.copyH (sup_le_sup_right hc _) le_sup_right
  have cx : Q.cost (pull a X) (pull d Y ⊔ W) ≤ Q.cost (pull a X) O :=
    Q.less le_sup_left (hO.trans le_sup_right)
  have cy : Q.cost (pull d Y) W ≤ Q.cost (pull d Y) O := Q.less le_sup_left hO
  unfold cost at cx cy u v
  linarith only [sub', cop, Q.mono e, cx, cy, u, v, budget]

end TwoUnicast.Law
