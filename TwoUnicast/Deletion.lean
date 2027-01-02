module

public import TwoUnicast.Graph

@[expose] public section
namespace TwoUnicast.Graph
open SpecDefs

lemma incidence (w : Wire) :
    (w ∈ oldWires ↔ w ≠ .J) ∧
    (w ∈ sinkL ↔ headV w = .tL) ∧ (w ∈ sinkR ↔ headV w = .tR) ∧
    (w ∈ portL ↔ tailV w = .sL) ∧ (w ∈ portR ↔ tailV w = .sR) := by
  cases w <;> decide

/-- At zero budget A uses only C,X. Conversely appending the constant
coordination word places no additional restriction on those encoders. -/
lemma deletion {L R : Type} (n : ℕ) (v : Wire → Var (L × R)) :
    Physical 0 n v ↔ v .J = ⊥ ∧ ∀ w ∈ oldWires,
      Fits (v w) (2^(width w * n)) ∧
      v w ≤ (if w = .A then v .C ⊔ v .X else input v w) := by
  rw [physical_iff]
  constructor
  · rintro ⟨cap,rule⟩
    have j : v .J = ⊥ := fixed (by simpa [Net.budget0,width] using cap .J)
    refine ⟨j,fun w _ => ⟨by rw [← Net.budget0]; exact cap w,?_⟩⟩
    split
    · subst w
      have a : v .A ≤ v .C ⊔ (v .X ⊔ v .J) := rule .A
      rwa [j,sup_bot_eq] at a
    · exact rule _
  · rintro ⟨j,h⟩
    constructor
    · intro w
      rw [Net.budget0]
      by_cases e : w = .J
      · subst w
        rw [j]
        exact ⟨Unit,inferInstance,fun _ => (),
          le_antisymm bot_le (dep.mpr fun _ _ _ => rfl),by simp [width]⟩
      exact (h w ((incidence w).1.mpr e)).1
    · intro w
      by_cases e : w = .J
      · rw [e,j]; exact bot_le
      have u := (h w ((incidence w).1.mpr e)).2
      split at u
      · subst w
        change v .A ≤ v .C ⊔ (v .X ⊔ v .J)
        rwa [j,sup_bot_eq]
      · exact u

end TwoUnicast.Graph
