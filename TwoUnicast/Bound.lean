module

public import TwoUnicast.Lift

@[expose] public section
noncomputable section
namespace TwoUnicast.Law
open SpecDefs
variable {Ω : Type} [Fintype Ω] (P : Law Ω)

lemma keySum {A U W K : Var Ω} {δ : ℝ}
    (h : P.cost K (W ⊔ (A ⊔ U)) ≤ δ) :
    P.H (A ⊔ (W ⊔ K)) ≤ P.H W + P.H A + P.H U + δ := by
  have ha : A ⊔ (W ⊔ K) ≤ K ⊔ (W ⊔ (A ⊔ U)) :=
    sup_le (le_sup_of_le_right (le_sup_of_le_right le_sup_left))
      (sup_le (le_sup_of_le_right le_sup_left) le_sup_left)
  unfold cost at h
  linarith only [h, P.mono ha, P.split (le_refl (A ⊔ U)), P.split (le_refl (W ⊔ (A ⊔ U)))]

lemma coreBound {L R C X Y K A B U V W : Var Ω} {t δ : ℝ}
    (sp : Splices L R) (hm : C ⊔ X ≤ L) (hy : Y ≤ R)
    (ha : A ≤ C ⊔ X) (hb : B ≤ C ⊔ Y)
    (cl : Cut L R (C ⊔ X) Y (A ⊔ B) (288*t))
    (cr : Cut R L Y (C ⊔ X) (A ⊔ B) (288*t))
    (full : 336*t - δ ≤ P.H (L ⊔ R))
    (core : 72*t - δ ≤ P.H (C ⊔ (X ⊔ (Y ⊔ K))))
    (cC : P.H C ≤ 24*t) (cX : P.H X ≤ 12*t) (cY : P.H Y ≤ 12*t)
    (cA : P.H A ≤ 26*t) (cB : P.H B ≤ 24*t) (cU : P.H U ≤ 12*t)
    (cV : P.H V ≤ 21*t) (cW : P.H W ≤ 24*t)
    (dC : P.cost C (W ⊔ (X ⊔ (Y ⊔ K))) ≤ 3*δ)
    (dX : P.cost X (W ⊔ (C ⊔ (Y ⊔ K))) ≤ 3*δ)
    (dY : P.cost Y (W ⊔ (C ⊔ (X ⊔ K))) ≤ 3*δ)
    (kA : P.cost K (W ⊔ (A ⊔ U)) ≤ 2*δ)
    (kB : P.cost K (W ⊔ (B ⊔ U)) ≤ 3*δ)
    (kC : P.cost K (W ⊔ (C ⊔ V)) ≤ 3*δ) : t ≤ 22*δ := by
  have budget : 288*t + P.H (C ⊔ X) + P.H Y - P.H L - P.H R ≤ δ := by
    linarith only [full, P.split (le_refl (L ⊔ R)), cC,cX,cY,P.split (le_refl (C ⊔ X))]
  have crossH := P.crossed (F := W ⊔ K) sp hm hy le_sup_left ha hb cl cr budget
  have dx : 72*t - δ ≤ P.H (Y ⊔ (C ⊔ (W ⊔ K))) + 3*δ := by
    have k : C ⊔ (X ⊔ (Y ⊔ K)) ≤ X ⊔ (W ⊔ (C ⊔ (Y ⊔ K))) := by
      rw [sup_left_comm C X]
      exact sup_le_sup_left le_sup_right _
    rw [cost, show W ⊔ (C ⊔ (Y ⊔ K)) = Y ⊔ (C ⊔ (W ⊔ K)) by ac_rfl] at dX
    rw [show W ⊔ (C ⊔ (Y ⊔ K)) = Y ⊔ (C ⊔ (W ⊔ K)) by ac_rfl] at k
    linarith only [P.mono k, core, dX]
  have dy : 72*t - δ ≤ P.H (C ⊔ X ⊔ (W ⊔ K)) + 3*δ := by
    have k : C ⊔ (X ⊔ (Y ⊔ K)) ≤ Y ⊔ (C ⊔ X ⊔ (W ⊔ K)) := by
      rw [show C ⊔ (X ⊔ (Y ⊔ K)) = Y ⊔ (C ⊔ X ⊔ K) by ac_rfl]
      exact sup_le_sup_left (sup_le_sup_left le_sup_right _) _
    rw [cost, show W ⊔ (C ⊔ (X ⊔ K)) = C ⊔ X ⊔ (W ⊔ K) by ac_rfl] at dY
    linarith only [P.mono k, core, dY]
  have dc : 72*t - δ ≤ P.H (W ⊔ K) + 24*t + 3*δ := by
    have k : C ⊔ (X ⊔ (Y ⊔ K)) ≤ C ⊔ (X ⊔ Y ⊔ (W ⊔ K)) := by
      rw [← sup_assoc X Y K]
      exact sup_le_sup_left (sup_le_sup_left le_sup_right _) _
    rw [cost, show W ⊔ (X ⊔ (Y ⊔ K)) = X ⊔ Y ⊔ (W ⊔ K) by ac_rfl] at dC
    linarith only [P.mono k, core, dC, cX,cY, P.split (le_refl (X ⊔ Y)),
      P.split (le_refl (X ⊔ Y ⊔ (W ⊔ K)))]
  linarith only [crossH, dx, dy, dc, P.keySum kA, P.keySum kB, P.keySum kC,
    cA,cB,cC,cU,cV,cW]

end TwoUnicast.Law
