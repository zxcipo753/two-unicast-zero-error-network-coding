module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Order.Setoid.Basic

/-! Deterministic two-unicast codes on the network in Table 1 of Peng and Wu, v1.1.1. -/

@[expose] public section
namespace TwoUnicast.SpecDefs

/-- A word is its equality partition. X ≤ Y means Y determines X. The join observes both. -/
abbrev Var (Ω : Type) := OrderDual (Setoid Ω)
/-- Two inputs yield the same word. -/
def same {Ω : Type} (X : Var Ω) : Ω → Ω → Prop := (OrderDual.ofDual X).r
/-- The equality partition of a deterministic function. -/
def obs {Ω A : Type} (f : Ω → A) : Var Ω := OrderDual.toDual (Setoid.ker f)
/-- Observe X after mapping a sample into its input space. -/
def pull {Ω Γ : Type} (f : Γ → Ω) (X : Var Ω) : Var Γ :=
  OrderDual.toDual (Setoid.comap f (OrderDual.ofDual X))
/-- The word can be represented using at most k letters. -/
def Fits {Ω : Type} (X : Var Ω) (k : ℕ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (f : Ω → A), X = obs f ∧ Fintype.card A ≤ k

/-- Table 1 vertices. Each source port and each internal or common word has its own relay. -/
inductive Vertex where
  | sL | sR | tL | tR | vC | vEC | vX | vEX | vY | vEY | vK | vEK
  | vPC | vEPC | vPX | vEPX | vPY | vEPY | vQB | vEQB | vQC | vEQC
  | aA | bA | aB | bB | aU | bU | aV | bV | aW | bW | aFC | bFC | aFX | bFX | aFY | bFY | aFK | bFK
  | aZC | aIC | aTC | bZC | aZX | aIX | aTX | bZX | aZY | aIY | aTY | bZY
  | aZK | aIK | aTK | bZK | aZPC | aIPC | aTPC | bZPC | aZPX | aIPX | aTPX | bZPX
  | aZPY | aIPY | aTPY | bZPY | aZQB | aIQB | aTQB | bZQB | aZQC | aIQC | aTQC | bZQC
  deriving DecidableEq
/-- The 54 original outputs and the optional coordination word J. -/
inductive Wire where
  | C | EC | X | EX | Y | EY | K | EK | PC | EPC | PX | EPX | PY | EPY | QB | EQB | QC | EQC
  | A | B | U | V | W | FC | FX | FY | FK
  | ZC | IC | TC | ZX | IX | TX | ZY | IY | TY | ZK | IK | TK | ZPC | IPC | TPC
  | ZPX | IPX | TPX | ZPY | IPY | TPY | ZQB | IQB | TQB | ZQC | IQC | TQC | J
  deriving DecidableEq

/-- The vertices of Table 1 in constructor order. -/
def vertices : List Vertex :=
  [.sL, .sR, .tL, .tR, .vC, .vEC, .vX, .vEX, .vY, .vEY, .vK, .vEK, .vPC, .vEPC, .vPX, .vEPX,
   .vPY, .vEPY, .vQB, .vEQB, .vQC, .vEQC, .aA, .bA, .aB, .bB, .aU, .bU, .aV, .bV, .aW, .bW,
   .aFC, .bFC, .aFX, .bFX, .aFY, .bFY, .aFK, .bFK, .aZC, .aIC, .aTC, .bZC, .aZX, .aIX, .aTX, .bZX,
   .aZY, .aIY, .aTY, .bZY, .aZK, .aIK, .aTK, .bZK, .aZPC, .aIPC, .aTPC, .bZPC, .aZPX, .aIPX,
   .aTPX, .bZPX, .aZPY, .aIPY, .aTPY, .bZPY, .aZQB, .aIQB, .aTQB, .bZQB, .aZQC, .aIQC, .aTQC, .bZQC]
/-- Every vertex occurs in the enumeration. -/
theorem mem_vertices (v : Vertex) : v ∈ vertices := by sorry
/-- The finite vertex set for Table 1. -/
instance : Fintype Vertex := Fintype.ofList vertices mem_vertices

/-- Sender of each word. The two outputs V and J share an encoder. -/
def tailV : Wire → Vertex
  | .C | .X | .EY | .EK | .EPC | .EPX | .PY | .QB | .QC => .sL
  | .EC | .EX | .Y | .K | .PC | .PX | .EPY | .EQB | .EQC => .sR
  | .A => .aA   | .B => .aB   | .U => .aU   | .V | .J => .aV   | .W => .aW
  | .FC => .aFC   | .FX => .aFX   | .FY => .aFY   | .FK => .aFK
  | .ZC => .aZC  | .IC => .aIC  | .TC => .aTC    | .ZX => .aZX  | .IX => .aIX  | .TX => .aTX
  | .ZY => .aZY  | .IY => .aIY  | .TY => .aTY    | .ZK => .aZK  | .IK => .aIK  | .TK => .aTK
  | .ZPC => .aZPC | .IPC => .aIPC | .TPC => .aTPC   | .ZPX => .aZPX | .IPX => .aIPX | .TPX => .aTPX
  | .ZPY => .aZPY | .IPY => .aIPY | .TPY => .aTPY   | .ZQB => .aZQB | .IQB => .aIQB | .TQB => .aTQB
  | .ZQC => .aZQC   | .IQC => .aIQC   | .TQC => .aTQC
/-- Receiving vertex of each word. I and T terminate at opposite sinks. -/
def headV : Wire → Vertex
  | .C => .vC   | .EC => .vEC   | .X => .vX   | .EX => .vEX   | .Y => .vY   | .EY => .vEY
  | .K => .vK   | .EK => .vEK   | .PC => .vPC   | .EPC => .vEPC   | .PX => .vPX   | .EPX => .vEPX
  | .PY => .vPY   | .EPY => .vEPY   | .QB => .vQB   | .EQB => .vEQB   | .QC => .vQC   | .EQC => .vEQC
  | .A => .bA   | .B => .bB   | .U => .bU   | .V => .bV   | .W => .bW
  | .FC => .bFC   | .FX => .bFX   | .FY => .bFY   | .FK => .bFK   | .ZC => .bZC
  | .IC | .IX | .TY | .TK | .TPC | .TPX | .IPY | .IQB | .IQC => .tL
  | .TC | .TX | .IY | .IK | .IPC | .IPX | .TPY | .TQB | .TQC => .tR
  | .ZX => .bZX   | .ZY => .bZY   | .ZK => .bZK   | .ZPC => .bZPC
  | .ZPX => .bZPX   | .ZPY => .bZPY   | .ZQB => .bZQB   | .ZQC => .bZQC   | .J => .aA
/-- Bits per use on each old wire. J has a placeholder here and a real budget below. -/
def width : Wire → ℕ
  | .C | .EC | .K | .EK | .PC | .EPC | .QB | .EQB | .QC | .EQC | .B | .W | .FC | .FK | .ZC | .IC
  | .TC | .ZK | .IK | .TK | .ZPC | .IPC | .TPC | .ZQB | .IQB | .TQB | .ZQC | .IQC | .TQC => 24
  | .X | .EX | .Y | .EY | .PX | .EPX | .PY | .EPY | .U | .FX | .FY | .ZX | .IX | .TX | .ZY | .IY
  | .TY | .ZPX | .IPX | .TPX | .ZPY | .IPY | .TPY => 12
  | .A => 26   | .V => 21   | .J => 0

/-- Encoder inputs in Table 1. Each final row gives the parents of Z, I and T in order. -/
def parents : Wire → List Wire
  | .C | .EC | .X | .EX | .Y | .EY | .K | .EK | .PC | .EPC | .PX | .EPX | .PY | .EPY | .QB | .EQB
  | .QC | .EQC => []
  | .A => [.C, .X, .J]   | .B => [.C, .Y]   | .U => [.C, .X, .Y]
  | .V | .J => [.X, .Y]   | .W => [.C, .X, .Y, .K]
  | .FC => [.A, .B, .PC]   | .FX => [.A, .B, .PX]   | .FY => [.A, .B, .PY]
  | .FK => [.W, .A, .U, .QB, .QC]
  | .ZC => [.FC, .PC, .EC]   | .IC => [.ZC, .EC]   | .TC => [.ZC, .C]
  | .ZX => [.FX, .PX, .EX]   | .IX => [.ZX, .EX]   | .TX => [.ZX, .X]
  | .ZY => [.FY, .PY, .EY]   | .IY => [.ZY, .EY]   | .TY => [.ZY, .Y]
  | .ZK => [.FK, .QB, .QC, .EK]   | .IK => [.ZK, .EK]   | .TK => [.ZK, .K]
  | .ZPC => [.FC, .W, .X, .Y, .K, .EPC]   | .IPC => [.ZPC, .EPC]   | .TPC => [.ZPC, .PC]
  | .ZPX => [.FX, .W, .C, .Y, .K, .EPX]   | .IPX => [.ZPX, .EPX]   | .TPX => [.ZPX, .PX]
  | .ZPY => [.FY, .W, .C, .X, .K, .EPY]   | .IPY => [.ZPY, .EPY]   | .TPY => [.ZPY, .PY]
  | .ZQB => [.FK, .QC, .W, .B, .U, .EQB]   | .IQB => [.ZQB, .EQB]   | .TQB => [.ZQB, .QB]
  | .ZQC => [.FK, .QB, .W, .C, .V, .EQC]   | .IQC => [.ZQC, .EQC]   | .TQC => [.ZQC, .QC]

/-- A topological numbering. The extra edge delays the A encoder and downstream layers. -/
def layer (aug : Bool) : Vertex → ℕ
  | .sL | .sR => 0   | .tL | .tR => 9 + aug.toNat
  | .vC | .vEC | .vX | .vEX | .vY | .vEY | .vK | .vEK | .vPC | .vEPC | .vPX | .vEPX | .vPY | .vEPY
  | .vQB | .vEQB | .vQC | .vEQC => 1
  | .aA => 2 + aug.toNat   | .bA | .bB | .bU | .bV | .bW => 3 + aug.toNat
  | .aB | .aU | .aV | .aW => 2
  | .aFC | .aFX | .aFY | .aFK => 4 + aug.toNat   | .bFC | .bFX | .bFY | .bFK => 5 + aug.toNat
  | .aZC | .aZX | .aZY | .aZK | .aZPC | .aZPX | .aZPY | .aZQB | .aZQC => 6 + aug.toNat
  | .aIC | .aTC | .aIX | .aTX | .aIY | .aTY | .aIK | .aTK | .aIPC | .aTPC | .aIPX | .aTPX | .aIPY
  | .aTPY | .aIQB | .aTQB | .aIQC | .aTQC => 8 + aug.toNat
  | .bZC | .bZX | .bZY | .bZK | .bZPC | .bZPX | .bZPY | .bZQB | .bZQC => 7 + aug.toNat

/-- A directed edge with its fixed capacity field. -/
structure Arc where
  tail : Vertex
  head : Vertex
  bits : ℕ
  deriving DecidableEq
/-- The output edge associated with one named word. -/
def mainArc (w : Wire) : Arc := ⟨tailV w, headV w, width w⟩
/-- One incoming copy per listed parent, except that J enters A directly. -/
def fan (w : Wire) : List Arc :=
  ((parents w).filter (· != .J)).map fun u => ⟨headV u, tailV w, width u⟩
/-- Original output words in construction order. -/
def oldWires : List Wire :=
  [.C, .EC, .X, .EX, .Y, .EY, .K, .EK, .PC, .EPC, .PX, .EPX, .PY, .EPY, .QB, .EQB, .QC, .EQC,
   .A, .B, .U, .V, .W, .FC, .FX, .FY, .FK, .ZC, .IC, .TC, .ZX, .IX, .TX, .ZY, .IY, .TY,
   .ZK, .IK, .TK, .ZPC, .IPC, .TPC, .ZPX, .IPX, .TPX, .ZPY, .IPY, .TPY, .ZQB, .IQB, .TQB, .ZQC, .IQC, .TQC]
/-- The base graph contains the output edges and all relay copies. -/
def base : List Arc := oldWires.flatMap fun w => mainArc w :: fan w
/-- The augmented graph adds the direct edge from the V encoder to the A encoder. -/
def graph (aug : Bool) : List Arc := if aug then mainArc .J :: base else base

/-- Full incoming tuple at the left sink. -/
def sinkL : List Wire := [.IC, .IX, .TY, .TK, .TPC, .TPX, .IPY, .IQB, .IQC]
/-- Full incoming tuple at the right sink. -/
def sinkR : List Wire := [.TC, .TX, .IY, .IK, .IPC, .IPX, .TPY, .TQB, .TQC]
/-- Joint observation of a wire list, constant for the empty list. -/
def pack {Ω : Type} (v : Wire → Var Ω) : List Wire → Var Ω
  | [] => ⊥   | [w] => v w
  | w :: u :: l => v w ⊔ pack v (u :: l)
/-- Each source sees its own message. Every other encoder sees its parent tuple. -/
def input {L R : Type} (v : Wire → Var (L × R)) (w : Wire) : Var (L × R) :=
  match tailV w with
  | .sL => obs Prod.fst   | .sR => obs Prod.snd
  | _ => pack v (parents w)
/-- Alphabet bound at length n. At η = 0 the word J is constant. -/
noncomputable def budget (η : ℝ) (n : ℕ) (w : Wire) : ℕ :=
  if w = .J then ⌊((2 : ℕ) : ℝ) ^ (η * n)⌋₊ else 2 ^ (width w * n)

/-- Deterministic local words with the stated alphabet bounds. Nonlinear maps are allowed. -/
structure Program (L R : Type) (η : ℝ) (n : ℕ) where
  v : Wire → Var (L × R)
  size : ∀ w, Fits (v w) (budget η n w)
  rule : ∀ w, v w ≤ input v w
/-- Two finite nonempty message sets, a program and two local decoders. -/
structure Block (η : ℝ) (n : ℕ) where
  L : Type
  R : Type
  [fl : Fintype L]
  [fr : Fintype R]
  [nl : Nonempty L]
  [nr : Nonempty R]
  net : Program L R η n
  left : L × R → L
  right : L × R → R
  dl : obs left ≤ pack net.v sinkL
  dr : obs right ≤ pack net.v sinkR
attribute [instance] Block.fl Block.fr Block.nl Block.nr

variable {η : ℝ} {n : ℕ}
/-- Both sinks are correct on every message pair. -/
def exactCode (c : Block η n) : Prop := ∀ m, c.left m = m.1 ∧ c.right m = m.2
/-- At least one decoder errs. -/
def failed (c : Block η n) (m : c.L × c.R) : Prop := ¬(c.left m = m.1 ∧ c.right m = m.2)
/-- Joint error probability under the uniform product law. -/
noncomputable def err (c : Block η n) : ℝ := open Classical in
  ((Finset.univ.filter (failed c)).card : ℝ) / Fintype.card (c.L × c.R)
/-- Bits per use for k messages in n uses, applied at positive lengths. -/
noncomputable def rate (n k : ℕ) : ℝ := Real.logb ((2 : ℕ) : ℝ) k / n
/-- Total bit deficit from the two source budgets. -/
noncomputable def delta (c : Block η n) : ℝ :=
  ((336 : ℕ) : ℝ) * n - Real.logb ((2 : ℕ) : ℝ) ((Fintype.card c.L : ℝ) * Fintype.card c.R)

/-- Simultaneous rate lower bounds on arbitrarily long blocks, exact or within ε error. -/
def supports (η : ℝ) (zero : Bool) (r : ℝ × ℝ) : Prop :=
  0 ≤ r.1 ∧ 0 ≤ r.2 ∧ ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, 0 < n ∧
    ∃ c : Block η n, (if zero then exactCode c else err c ≤ ε) ∧
      r.1 - ε ≤ rate n (Fintype.card c.L) ∧ r.2 - ε ≤ rate n (Fintype.card c.R)
/-- Closure of the supported rate pairs. The true flag requires zero error. -/
def region (η : ℝ) (zero : Bool) : Set (ℝ × ℝ) := closure {r | supports η zero r}
/-- The rate pair saturating both source budgets. -/
def corner : ℝ × ℝ := (((168 : ℕ) : ℝ), ((168 : ℕ) : ℝ))
end TwoUnicast.SpecDefs

noncomputable section
namespace TwoUnicast
open SpecDefs

/-- Finite probability law on its support, with all atom weights strictly positive. -/
structure Law (Ω : Type) [Fintype Ω] where
  p : Ω → ℝ
  pos : ∀ x, 0 < p x
  total : ∑ x, p x = 1

namespace Law
open scoped Classical
/-- Each atom of the uniform law has positive mass. -/
theorem uniform_pos (A : Type) [Fintype A] [Nonempty A] : 0 < (Fintype.card A : ℝ)⁻¹ := by sorry
/-- The uniform masses sum to one. -/
theorem uniform_total (A : Type) [Fintype A] [Nonempty A] :
    ∑ _ : A, (Fintype.card A : ℝ)⁻¹ = 1 := by sorry
/-- Equal mass on each element of a finite nonempty type. -/
def uniform (A : Type) [Fintype A] [Nonempty A] : Law A where
  p _ := (Fintype.card A : ℝ)⁻¹
  pos _ := uniform_pos A
  total := uniform_total A
section
variable {Ω : Type} [Fintype Ω] (P : Law Ω)
/-- Probability of the X-class containing x. -/
def mass (X : Var Ω) (x : Ω) : ℝ := ∑ y, if same X x y then P.p y else 0
/-- Shannon entropy of X in bits. -/
def H (X : Var Ω) : ℝ := ∑ x, P.p x * (-Real.logb ((2 : ℕ) : ℝ) (P.mass X x))
/-- Conditional entropy of X given Y. -/
def cost (X Y : Var Ω) := P.H (X ⊔ Y) - P.H Y
end
variable {Γ Ω : Type} [Fintype Γ] [Fintype Ω]
/-- The sample map f reproduces the probability of every observed X-class under Q. -/
def Matches (P : Law Γ) (f : Γ → Ω) (Q : Law Ω) (X : Var Ω) : Prop :=
  ∀ x, (∑ a, if same X x (f a) then P.p a else 0) = Q.mass X x
end Law

namespace Net
variable {n : ℕ} (c : Block 0 n)
/-- Words of the base code. -/
abbrev v := c.net.v
/-- Left message. -/
abbrev l := obs (@Prod.fst c.L c.R)
/-- Right message. -/
abbrev r := obs (@Prod.snd c.L c.R)
/-- Uniform law on the message product. -/
abbrev μ := Law.uniform (c.L × c.R)

/-- The nine rows of Table 1. -/
inductive Label where | C | X | Y | K | PC | PX | PY | QB | QC
/-- Target port i from its source. -/
def target : Label → Wire
  | .C => .C   | .X => .X   | .Y => .Y   | .K => .K
  | .PC => .PC   | .PX => .PX   | .PY => .PY   | .QB => .QB   | .QC => .QC
/-- Private port of the opposite source. -/
def sidePort : Label → Wire
  | .C => .EC   | .X => .EX   | .Y => .EY   | .K => .EK
  | .PC => .EPC   | .PX => .EPX   | .PY => .EPY   | .QB => .EQB   | .QC => .EQC
/-- The common input to both terminal encoders. -/
def commonWire : Label → Wire
  | .C => .ZC   | .X => .ZX   | .Y => .ZY   | .K => .ZK
  | .PC => .ZPC   | .PX => .ZPX   | .PY => .ZPY   | .QB => .ZQB   | .QC => .ZQC
/-- Oᵢ is the parent tuple of the common encoder without its final port Eᵢ. -/
def observation (i : Label) := (parents (commonWire i)).dropLast
/-- Budget minus message entropy for the owner of Eᵢ. -/
def oppositeDeficit (i : Label) : ℝ :=
  ((168 : ℕ) : ℝ) * n - (μ c).H (if tailV (target i) = .sL then r c else l c)
end Net

/-- Theorem 1. The finite gap, closed regions and nine-bit repair for deterministic codes. -/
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
        Fits (c.net.v .J) 512 ∧ exactCode c) := by sorry

namespace Net
open Law
/-- Lemma 1. Both entropy bounds hold on every row of every exact base code. -/
theorem lemma1 : ∀ (n : ℕ) (b : Block 0 n), exactCode b → ∀ i : Label,
    (μ b).cost (v b (target i)) (v b (sidePort i) ⊔ pack (v b) (observation i)) ≤ delta b ∧
    (μ b).cost (v b (target i)) (pack (v b) (observation i)) ≤ delta b + oppositeDeficit b i := by sorry

/-- Lemma 2. Both entropy bounds hold for every coupling of the (C,X) and Y marginals. -/
theorem lemma2 : ∀ (n : ℕ) (c : Block 0 n), exactCode c →
    ∀ (Γ : Type) [Fintype Γ] (P : Law Γ) (f : Γ → c.L × c.R),
    P.Matches f (μ c) (v c .C ⊔ v c .X) → P.Matches f (μ c) (v c .Y) →
    P.cost (pull f (v c .C ⊔ v c .X)) (pull f (v c .A ⊔ v c .B)) ≤ delta c ∧
    P.cost (pull f (v c .Y)) (pull f (v c .A ⊔ v c .B)) ≤ delta c := by sorry
end Net
end TwoUnicast
