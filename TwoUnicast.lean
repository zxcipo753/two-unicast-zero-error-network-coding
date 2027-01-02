module

public import TwoUnicast.MainTheorem
public import TwoUnicast.Coupling

@[expose] public section
namespace TwoUnicast
open SpecDefs Net

/-- Theorem 1, with both finite-block bounds and both closed-region conclusions. -/
theorem theorem1 :
    Fintype.card Vertex = 76 ∧ base.length = 160 ∧
    (∀ e ∈ base, layer false e.tail < layer false e.head) ∧
    (∀ n : ℕ, 0 < n → ∃ c : Block 0 n,
      Fintype.card c.L = 2^(168*n) ∧ Fintype.card c.R = 2^(168*n) ∧
      err c ≤ ((2:ℕ):ℝ)^(-(n:ℝ)/((27:ℕ):ℝ))) ∧
    (∀ (n : ℕ) (c : Block 0 n), 0 < n → exactCode c →
      (n : ℝ)/((26:ℕ):ℝ) ≤ ((336:ℕ):ℝ)*n - Real.logb ((2:ℕ):ℝ) ((Fintype.card c.L : ℝ) * Fintype.card c.R) ∧
      rate n (Fintype.card c.L) + rate n (Fintype.card c.R) ≤ ((336:ℕ):ℝ) - 1/((26:ℕ):ℝ)) ∧
    corner ∈ region 0 false ∧ corner ∉ region 0 true ∧
    graph true = ⟨.aV,.aA,0⟩ :: base ∧
    (∀ η : ℝ, 0 < η → corner ∈ region η true) ∧
    (∀ (η : ℝ) (n : ℕ), 0 < n → ((9:ℕ):ℝ) ≤ η * ((n+1 : ℕ) : ℝ) →
      ∃ c : Block η (n+1), Fintype.card c.L = 2^(168*n) ∧ Fintype.card c.R = 2^(168*n) ∧
        Fits (c.net.v .J) 512 ∧ exactCode c) := by
  simp only [Nat.cast_ofNat]
  exact ⟨Graph.countV, Graph.countE, Graph.rising false, Field.plainBlock,
    fun _ c hn h => ⟨finiteGap c h, Regions.blockSum c hn h⟩,
    Regions.vanishing, Regions.excluded, rfl, fun _ h => Regions.coordinated h,
    Field.augmentedBlock⟩

end TwoUnicast
