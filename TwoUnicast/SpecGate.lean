module

public import TwoUnicast.SpecDefs

@[expose] public section
namespace TwoUnicast.SpecGate
open TwoUnicast.SpecDefs

/-- The physical graph with all fan-out edges and its one-edge extension. -/
def dagStructureStmt : Prop :=
  Fintype.card Vertex = 76 ∧ base.length = 160 ∧ (graph true).length = 161 ∧
  graph false = base ∧ graph true = ⟨.aV,.aA,0⟩ :: base ∧
  (base.map Arc.bits).sum = 3064 ∧
  ((portL.map width).sum = 168 ∧ (portR.map width).sum = 168 ∧
    (sinkL.map width).sum = 168 ∧ (sinkR.map width).sum = 168) ∧
  (∀ w, (w ∈ oldWires ↔ w ≠ .J) ∧
    (w ∈ sinkL ↔ headV w = .tL) ∧ (w ∈ sinkR ↔ headV w = .tR) ∧
    (w ∈ portL ↔ tailV w = .sL) ∧ (w ∈ portR ↔ tailV w = .sR)) ∧
  (∀ aug, ∀ e ∈ graph aug, layer aug e.tail < layer aug e.head) ∧
  (∀ aug a b k, Walk aug a b k → k ≤ 9 + aug.toNat) ∧
  Walk false .sL .tL 9 ∧ Walk true .sL .tL 10

/-- Relay recoding equivalence, real helper capacity and exact deletion at zero. -/
def relayDeletionStmt : Prop :=
  (∀ (η : ℝ) (n : ℕ), budget η n .J = ⌊(2 : ℝ) ^ (η * n)⌋₊) ∧
  (∀ (L R : Type) (η : ℝ) (n : ℕ) (v : Wire → Var (L × R)), Physical η n v ↔
    (∀ w, Fits (v w) (budget η n w)) ∧ ∀ w, v w ≤ input v w) ∧
  (∀ (L R : Type) (n : ℕ) (v : Wire → Var (L × R)), Physical 0 n v ↔
    v .J = ⊥ ∧ ∀ w ∈ oldWires, Fits (v w) (2^(width w * n)) ∧
      v w ≤ (if w = .A then v .C ⊔ v .X else input v w))

/-- Input-independent random tapes and the two individual converse bounds. -/
def cutBoundsStmt : Prop :=
  (∀ (η : ℝ) (n : ℕ) (r : RandomBlock η n), ∃ t, err (r.run t) ≤ tapeError r) ∧
  (∀ (η : ℝ) (n : ℕ) (r : RandomBlock η n), tapeError r = 0 → ∃ t, exactCode (r.run t)) ∧
  (∀ (η : ℝ) (n : ℕ) (c : Block η n),
    (1 - err c) * (Fintype.card c.L : ℝ) ≤ (2:ℝ)^(168*n) ∧
    (1 - err c) * (Fintype.card c.R : ℝ) ≤ (2:ℝ)^(168*n)) ∧
  ∀ η z, region η z ⊆ {r | r.1 ≤ 168 ∧ r.2 ≤ 168}

/-- Binary erasure syndrome at every positive block length. -/
def lemSyndromeExistenceStmt : Prop :=
  ∀ n : ℕ, 0 < n →
    ∃ H : SyndromeMatrix n,
      syndromeFailFrac H ≤ (2 : ℝ) ^ (-(n : ℝ) / 27)

/-- The full finite message product, joint error and closed-region membership. -/
def vanishingStmt : Prop :=
  (∀ n : ℕ, 0 < n → ∃ c : Block 0 n,
    Fintype.card c.L = 2^(168*n) ∧ Fintype.card c.R = 2^(168*n) ∧
    err c ≤ (2:ℝ)^(-(n:ℝ)/27)) ∧ corner ∈ region 0 false

/-- All zero-error programs, including nonlinear recodings and nonsaturated ports. -/
def converseStmt : Prop :=
  (∀ (n : ℕ) (c : Block 0 n), exactCode c →
    (n : ℝ)/26 ≤ 336*n - Real.logb 2 ((Fintype.card c.L : ℝ) * Fintype.card c.R)) ∧
  (∀ (n : ℕ) (c : Block 0 n), 0 < n → exactCode c →
    rate n (Fintype.card c.L) + rate n (Fintype.card c.R) ≤ 336 - 1/26) ∧
  region 0 true ⊆ {r | r.1 + r.2 ≤ 336 - 1/26}

/-- Nine bits on one edge, the corner closure and the jump of the sum supremum. -/
def singleEdgeStmt : Prop :=
  (∀ (η : ℝ) (n : ℕ), 0 < n → 9 ≤ η * ((n+1 : ℕ) : ℝ) →
    ∃ c : Block η (n+1), Fintype.card c.L = 2^(168*n) ∧ Fintype.card c.R = 2^(168*n) ∧
      Fits (c.net.v .J) 512 ∧ exactCode c) ∧
  (sums 0).Nonempty ∧ sumCapacity 0 ≤ 336 - 1/26 ∧
  ∀ η : ℝ, 0 < η → corner ∈ region η true ∧ sumCapacity η = 336 ∧
    1/26 ≤ sumCapacity η - sumCapacity 0

/-- For one unicast pair, expurgation attains the same closed region on every finite DAG. -/
def onePairStmt : Prop :=
  (∀ (G : SingleNet) (n : ℕ) (c : Single G n),
    (Fintype.card c.M : ℝ) ≤ 2 * (success c).card →
    ∃ d : Single G n, (∀ x, d.read x = x) ∧ Fintype.card d.M = (success c).card ∧
      Real.logb 2 (Fintype.card c.M) ≤ 1 + Real.logb 2 (Fintype.card d.M)) ∧
  ∀ G : SingleNet, singleRegion G false = singleRegion G true

/-- Separation for two pairs, corner restoration, and minimality. -/
def thmMainStmt : Prop :=
  dagStructureStmt ∧ relayDeletionStmt ∧ vanishingStmt ∧ converseStmt ∧ singleEdgeStmt ∧
  corner ∈ region 0 false ∧ corner ∉ region 0 true ∧
  region 0 false ≠ region 0 true ∧ onePairStmt

/-- All of the preceding closed assertions. -/
def VerifiedBundleStmt : Prop :=
  dagStructureStmt ∧
  relayDeletionStmt ∧
  cutBoundsStmt ∧
  lemSyndromeExistenceStmt ∧
  vanishingStmt ∧
  converseStmt ∧
  singleEdgeStmt ∧
  onePairStmt ∧
  thmMainStmt

end TwoUnicast.SpecGate
