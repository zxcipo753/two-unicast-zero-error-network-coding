module

public import TwoUnicast.Regions
public import TwoUnicast.Deletion

@[expose] public section
namespace TwoUnicast
open SpecDefs SpecGate

theorem gate_dagStructureStmt : SpecGate.dagStructureStmt :=
  ⟨Graph.countV,Graph.countE,Graph.countAug,rfl,rfl,Graph.total,Graph.ports,
    Graph.incidence,Graph.rising,Graph.maxDepth,Graph.basePath,Graph.augPath⟩

theorem gate_relayDeletionStmt : SpecGate.relayDeletionStmt :=
  ⟨fun _ _ => rfl,fun _ _ _ _ v => physical_iff v,fun _ _ => Graph.deletion⟩

theorem gate_cutBoundsStmt : SpecGate.cutBoundsStmt :=
  ⟨fun _ _ => Regions.fixTape,fun _ _ => Regions.fixExact,
    fun _ _ => Cuts.cutBounds,Regions.box⟩

theorem gate_lemSyndromeExistenceStmt : SpecGate.lemSyndromeExistenceStmt :=
  Syndrome.lemSyndromeExistence_proof

theorem gate_vanishingStmt : SpecGate.vanishingStmt :=
  ⟨Field.plainBlock,Regions.vanishing⟩

theorem gate_converseStmt : SpecGate.converseStmt :=
  ⟨fun _ => Net.finiteGap,fun _ => Regions.blockSum,Regions.closedGap⟩

theorem gate_singleEdgeStmt : SpecGate.singleEdgeStmt :=
  ⟨Field.augmentedBlock,Regions.baseNonempty,Regions.baseSum,fun _ h =>
    ⟨Regions.coordinated h,Regions.positiveSum h,Regions.jump h⟩⟩

theorem gate_onePairStmt : SpecGate.onePairStmt :=
  ⟨fun _ _ => One.expurgation,One.minimal⟩

theorem gate_thmMainStmt : SpecGate.thmMainStmt :=
  ⟨gate_dagStructureStmt,gate_relayDeletionStmt,gate_vanishingStmt,gate_converseStmt,
    gate_singleEdgeStmt,Regions.vanishing,Regions.excluded,
    fun eq => Regions.excluded (eq ▸ Regions.vanishing),gate_onePairStmt⟩

theorem verified_bundle : SpecGate.dagStructureStmt ∧
    SpecGate.relayDeletionStmt ∧
    SpecGate.cutBoundsStmt ∧
    SpecGate.lemSyndromeExistenceStmt ∧
    SpecGate.vanishingStmt ∧
    SpecGate.converseStmt ∧
    SpecGate.singleEdgeStmt ∧
    SpecGate.onePairStmt ∧
    SpecGate.thmMainStmt := ⟨gate_dagStructureStmt,
    gate_relayDeletionStmt,
    gate_cutBoundsStmt,
    gate_lemSyndromeExistenceStmt,
    gate_vanishingStmt,
    gate_converseStmt,
    gate_singleEdgeStmt,
    gate_onePairStmt,
    gate_thmMainStmt⟩

theorem gate_VerifiedBundleStmt : SpecGate.VerifiedBundleStmt :=
  verified_bundle

theorem dagStructureStmt_rfl : SpecGate.dagStructureStmt =
  (Fintype.card Vertex = 76 ∧ base.length = 160 ∧ (graph true).length = 161 ∧
  graph false = base ∧ graph true = ⟨.aV,.aA,0⟩ :: base ∧
  (base.map Arc.bits).sum = 3064 ∧
  ((portL.map width).sum = 168 ∧ (portR.map width).sum = 168 ∧
    (sinkL.map width).sum = 168 ∧ (sinkR.map width).sum = 168) ∧
  (∀ w, (w ∈ oldWires ↔ w ≠ .J) ∧
    (w ∈ sinkL ↔ headV w = .tL) ∧ (w ∈ sinkR ↔ headV w = .tR) ∧
    (w ∈ portL ↔ tailV w = .sL) ∧ (w ∈ portR ↔ tailV w = .sR)) ∧
  (∀ aug, ∀ e ∈ graph aug, layer aug e.tail < layer aug e.head) ∧
  (∀ aug a b k, Walk aug a b k → k ≤ 9 + aug.toNat) ∧
  Walk false .sL .tL 9 ∧ Walk true .sL .tL 10) := rfl

theorem relayDeletionStmt_rfl : SpecGate.relayDeletionStmt =
  ((∀ (η : ℝ) (n : ℕ), budget η n .J = ⌊(2 : ℝ) ^ (η * n)⌋₊) ∧
  (∀ (L R : Type) (η : ℝ) (n : ℕ) (v : Wire → Var (L × R)), Physical η n v ↔
    (∀ w, Fits (v w) (budget η n w)) ∧ ∀ w, v w ≤ input v w) ∧
  (∀ (L R : Type) (n : ℕ) (v : Wire → Var (L × R)), Physical 0 n v ↔
    v .J = ⊥ ∧ ∀ w ∈ oldWires, Fits (v w) (2^(width w * n)) ∧
      v w ≤ (if w = .A then v .C ⊔ v .X else input v w))) := rfl

theorem cutBoundsStmt_rfl : SpecGate.cutBoundsStmt =
  ((∀ (η : ℝ) (n : ℕ) (r : RandomBlock η n), ∃ t, err (r.run t) ≤ tapeError r) ∧
  (∀ (η : ℝ) (n : ℕ) (r : RandomBlock η n), tapeError r = 0 → ∃ t, exactCode (r.run t)) ∧
  (∀ (η : ℝ) (n : ℕ) (c : Block η n),
    (1 - err c) * (Fintype.card c.L : ℝ) ≤ (2:ℝ)^(168*n) ∧
    (1 - err c) * (Fintype.card c.R : ℝ) ≤ (2:ℝ)^(168*n)) ∧
  ∀ η z, region η z ⊆ {r | r.1 ≤ 168 ∧ r.2 ≤ 168}) := rfl

theorem lemSyndromeExistenceStmt_rfl : SpecGate.lemSyndromeExistenceStmt =
  (∀ n : ℕ, 0 < n →
    ∃ H : SyndromeMatrix n,
      syndromeFailFrac H ≤ (2 : ℝ) ^ (-(n : ℝ) / 27)) := rfl

theorem vanishingStmt_rfl : SpecGate.vanishingStmt =
  ((∀ n : ℕ, 0 < n → ∃ c : Block 0 n,
    Fintype.card c.L = 2^(168*n) ∧ Fintype.card c.R = 2^(168*n) ∧
    err c ≤ (2:ℝ)^(-(n:ℝ)/27)) ∧ corner ∈ region 0 false) := rfl

theorem converseStmt_rfl : SpecGate.converseStmt =
  ((∀ (n : ℕ) (c : Block 0 n), exactCode c →
    (n : ℝ)/26 ≤ 336*n - Real.logb 2 ((Fintype.card c.L : ℝ) * Fintype.card c.R)) ∧
  (∀ (n : ℕ) (c : Block 0 n), 0 < n → exactCode c →
    rate n (Fintype.card c.L) + rate n (Fintype.card c.R) ≤ 336 - 1/26) ∧
  region 0 true ⊆ {r | r.1 + r.2 ≤ 336 - 1/26}) := rfl

theorem singleEdgeStmt_rfl : SpecGate.singleEdgeStmt =
  ((∀ (η : ℝ) (n : ℕ), 0 < n → 9 ≤ η * ((n+1 : ℕ) : ℝ) →
    ∃ c : Block η (n+1), Fintype.card c.L = 2^(168*n) ∧ Fintype.card c.R = 2^(168*n) ∧
      Fits (c.net.v .J) 512 ∧ exactCode c) ∧
  (sums 0).Nonempty ∧ sumCapacity 0 ≤ 336 - 1/26 ∧
  ∀ η : ℝ, 0 < η → corner ∈ region η true ∧ sumCapacity η = 336 ∧
    1/26 ≤ sumCapacity η - sumCapacity 0) := rfl

theorem onePairStmt_rfl : SpecGate.onePairStmt =
  ((∀ (G : SingleNet) (n : ℕ) (c : Single G n),
    (Fintype.card c.M : ℝ) ≤ 2 * (success c).card →
    ∃ d : Single G n, (∀ x, d.read x = x) ∧ Fintype.card d.M = (success c).card ∧
      Real.logb 2 (Fintype.card c.M) ≤ 1 + Real.logb 2 (Fintype.card d.M)) ∧
  ∀ G : SingleNet, singleRegion G false = singleRegion G true) := rfl

theorem thmMainStmt_rfl : SpecGate.thmMainStmt =
  (dagStructureStmt ∧ relayDeletionStmt ∧ vanishingStmt ∧ converseStmt ∧ singleEdgeStmt ∧
  corner ∈ region 0 false ∧ corner ∉ region 0 true ∧
  region 0 false ≠ region 0 true ∧ onePairStmt) := rfl

theorem VerifiedBundleStmt_rfl : SpecGate.VerifiedBundleStmt =
  (dagStructureStmt ∧
  relayDeletionStmt ∧
  cutBoundsStmt ∧
  lemSyndromeExistenceStmt ∧
  vanishingStmt ∧
  converseStmt ∧
  singleEdgeStmt ∧
  onePairStmt ∧
  thmMainStmt) := rfl

end TwoUnicast
