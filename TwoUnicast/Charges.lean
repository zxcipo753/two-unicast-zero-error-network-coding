module

public import TwoUnicast.Copy

@[expose] public section
noncomputable section
namespace TwoUnicast.Law
open SpecDefs

variable {Ω : Type} [Fintype Ω] (P : Law Ω)
variable {A B C D E G I J K M O R S T U V W X Y Z : Var Ω}

def cost (X Y : Var Ω) := P.H (X ⊔ Y) - P.H Y

lemma less (h : A ≤ X ⊔ B) (k : Y ≤ B) : P.cost A B ≤ P.cost X Y := by
  have t : A ⊔ B ≤ (X ⊔ Y) ⊔ B :=
    sup_le (h.trans (sup_le_sup_right le_sup_left _)) le_sup_right
  unfold cost
  linarith only [P.shannon t le_sup_right k]

lemma bound (h : A ≤ X ⊔ B) : P.cost A B ≤ P.H X := by
  unfold cost
  exact sub_le_iff_le_add.mpr (P.split (sup_le h le_sup_right))

lemma insert (X : Var Ω) (h : Y ≤ X ⊔ B) :
    P.cost A B ≤ P.H X + P.cost A Y := by
  have g := P.less (A := A) (B := X ⊔ B) (X := A) le_sup_left h
  have f : A ⊔ B ≤ A ⊔ (X ⊔ B) := sup_le_sup_left le_sup_right _
  unfold cost at *
  linarith only [g, P.mono f, P.split (le_refl (X ⊔ B))]

lemma addCost (X : Var Ω) (h : Y ≤ X ⊔ B) (j : A ≤ C ⊔ (X ⊔ B)) :
    P.cost A B ≤ P.cost X B + P.cost C Y := by
  have g := P.less j h
  have f : A ⊔ B ≤ A ⊔ (X ⊔ B) := sup_le_sup_left le_sup_right _
  unfold cost at *
  linarith only [g, P.mono f]

/-- Both enlarged receiver views contain (i,Z,E). Charge their intersection once. -/
lemma simultaneous {c t δ : ℝ}
    (hi : I ≤ S) (he : E ≤ T)
    (hz : Z ⊔ E ≤ O)
    (s : P.cost S (Z ⊔ E) ≤ t - c)
    (u : P.cost T (Z ⊔ I) ≤ t - c)
    (ci : P.H I ≤ c) (cz : P.H Z ≤ c)
    (full : 2*t - δ ≤ P.H (S ⊔ T)) :
    P.cost I O ≤ δ := by
  have a : S ⊔ T ≤ (S ⊔ (Z ⊔ E)) ⊔ (T ⊔ (Z ⊔ I)) :=
    sup_le_sup le_sup_left le_sup_left
  have b : I ⊔ (Z ⊔ E) ≤ S ⊔ (Z ⊔ E) := sup_le_sup_right hi _
  have d : I ⊔ (Z ⊔ E) ≤ T ⊔ (Z ⊔ I) :=
    sup_le (le_sup_of_le_right le_sup_right) (sup_le (le_sup_of_le_right le_sup_left) (he.trans le_sup_left))
  have k := P.shannon a b d
  have red := P.less (A := I) (B := O) (X := I) le_sup_left (Y := Z ⊔ E)
    hz
  unfold cost at *
  linarith only [red, k, full, ci, cz, s, u, P.split (le_refl (Z ⊔ I))]

/-- Accounting for the common F once. G is all auxiliary data, D omits
the port X. The estimate is valid for either of the two key masks. -/
lemma secondary {g c δ : ℝ}
    (hi : I ⊔ B ≤ R) (hG : G ≤ X ⊔ D)
    (hD : P.H D ≤ g - c) (hF : P.H A ≤ c)
    (hport : g - δ ≤ P.cost G R)
    (hp : P.cost X (A ⊔ (D ⊔ B)) ≤ δ)
    (hr : P.cost I (X ⊔ (A ⊔ (D ⊔ B))) ≤ δ) :
    P.cost I B ≤ 3*δ := by
  have l := P.less (A := G) (X := G) le_sup_left hi
  have m : G ⊔ (I ⊔ B) ≤ I ⊔ (X ⊔ (A ⊔ (D ⊔ B))) := by
    have w : X ⊔ D ≤ X ⊔ (A ⊔ (D ⊔ B)) :=
      sup_le_sup_left (le_sup_of_le_right le_sup_left) _
    exact sup_le (le_sup_of_le_right (hG.trans w)) (sup_le_sup_left
      (le_sup_of_le_right (le_sup_of_le_right le_sup_right)) _)
  unfold cost at *
  linarith only [hD, hF, hport, hp, hr, l, P.mono m,
    P.split (le_refl (D ⊔ B)), P.split (le_refl (A ⊔ (D ⊔ B)))]

lemma directKey {g δ : ℝ} (hi : I ⊔ B ≤ R) (hG : P.H D ≤ g)
    (hport : g - δ ≤ P.cost D R) (hr : P.cost I (D ⊔ B) ≤ δ) :
    P.cost I B ≤ 2*δ := by
  have l := P.less (A := D) (X := D) le_sup_left hi
  have m : D ⊔ (I ⊔ B) ≤ I ⊔ (D ⊔ B) := by rw [sup_left_comm]
  unfold cost at *
  linarith only [hG, hport, hr, l, P.mono m, P.split (le_refl (D ⊔ B))]

end TwoUnicast.Law
