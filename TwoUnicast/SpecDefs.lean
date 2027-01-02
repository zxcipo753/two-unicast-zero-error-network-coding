module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Setoid.Basic
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Data.Fintype.Quotient

@[expose] public section

namespace TwoUnicast.SpecDefs

abbrev GF8 : Type := Fin 3 → ZMod 2

def gf8One : GF8
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 0

def gf8Mul (a b : GF8) : GF8
  | ⟨0, _⟩ => a 0 * b 0 + a 1 * b 2 + a 2 * b 1
  | ⟨1, _⟩ => a 0 * b 1 + a 1 * b 0 + a 1 * b 2 + a 2 * b 1 + a 2 * b 2
  | ⟨2, _⟩ => a 0 * b 2 + a 1 * b 1 + a 2 * b 0 + a 2 * b 2

abbrev SyndromeMatrix (n : ℕ) : Type :=
  Matrix (Fin (2 * n)) (Fin (4 * n) × Fin 3) (ZMod 2)

def syndromeGoodOn {n : ℕ} (H : SyndromeMatrix n) (E : Finset (Fin (4 * n))) : Prop :=
  ∀ v : Fin (4 * n) → GF8, (∀ i, i ∉ E → v i = 0) →
    H.mulVec (Function.uncurry v) = 0 → v = 0

def coincidenceSet {n : ℕ} (x y : Fin (4 * n) → GF8) : Finset (Fin (4 * n)) :=
  Finset.univ.filter (fun i => x i = y i)

def zeroSet {n : ℕ} (z : Fin (4 * n) → GF8) : Finset (Fin (4 * n)) :=
  Finset.univ.filter (fun i => z i = 0)

noncomputable def syndromeFailFrac {n : ℕ} (H : SyndromeMatrix n) : ℝ :=
  letI : DecidablePred (fun p : (Fin (4 * n) → GF8) × (Fin (4 * n) → GF8) =>
      ¬ syndromeGoodOn H (coincidenceSet p.1 p.2)) := Classical.decPred _
  ((Finset.univ.filter (fun p : (Fin (4 * n) → GF8) × (Fin (4 * n) → GF8) =>
      ¬ syndromeGoodOn H (coincidenceSet p.1 p.2))).card : ℝ) /
    (Fintype.card ((Fin (4 * n) → GF8) × (Fin (4 * n) → GF8)) : ℝ)


/-- A word is represented by its equality partition. X ≤ Y means that
knowing Y determines X. Join is the tuple of two words. -/
abbrev Var (Ω : Type) := OrderDual (Setoid Ω)

def same {Ω : Type} (X : Var Ω) : Ω → Ω → Prop := (OrderDual.ofDual X).r

def obs {Ω A : Type} (f : Ω → A) : Var Ω := OrderDual.toDual (Setoid.ker f)

def pull {Ω Γ : Type} (f : Γ → Ω) (X : Var Ω) : Var Γ :=
  OrderDual.toDual (Setoid.comap f (OrderDual.ofDual X))

def Fits {Ω : Type} (X : Var Ω) (k : ℕ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (f : Ω → A), X = obs f ∧ Fintype.card A ≤ k

/-! ## Table 1. J is the coordination edge, with a singleton
alphabet when deleted. All other letters name the main output edges.
Every entry of the parent lists becomes a separate relay edge except
J itself, which enters A directly. V and J share the encoder aV. -/

inductive Vertex where
  | sL | sR | tL | tR | vC | vEC | vX | vEX | vY
  | vEY | vK | vEK | vPC | vEPC | vPX | vEPX | vPY | vEPY
  | vQB | vEQB | vQC | vEQC | aA | bA | aB | bB | aU
  | bU | aV | bV | aW | bW | aFC | bFC | aFX | bFX
  | aFY | bFY | aFK | bFK | aZC | aIC | aTC | bZC | aZX
  | aIX | aTX | bZX | aZY | aIY | aTY | bZY | aZK | aIK
  | aTK | bZK | aZPC | aIPC | aTPC | bZPC | aZPX | aIPX | aTPX
  | bZPX | aZPY | aIPY | aTPY | bZPY | aZQB | aIQB | aTQB | bZQB
  | aZQC | aIQC | aTQC | bZQC
  deriving DecidableEq

inductive Wire where
  | C | EC | X | EX | Y | EY | K | EK | PC
  | EPC | PX | EPX | PY | EPY | QB | EQB | QC | EQC
  | A | B | U | V | W | FC | FX | FY | FK
  | ZC | IC | TC | ZX | IX | TX | ZY | IY | TY
  | ZK | IK | TK | ZPC | IPC | TPC | ZPX | IPX | TPX
  | ZPY | IPY | TPY | ZQB | IQB | TQB | ZQC | IQC | TQC
  | J
  deriving DecidableEq

/-- The vertices of Table 1 in constructor order. -/
def vertices : List Vertex :=
  [.sL, .sR, .tL, .tR, .vC, .vEC, .vX, .vEX, .vY, .vEY, .vK, .vEK, .vPC, .vEPC, .vPX, .vEPX,
   .vPY, .vEPY, .vQB, .vEQB, .vQC, .vEQC, .aA, .bA, .aB, .bB, .aU, .bU, .aV, .bV, .aW, .bW,
   .aFC, .bFC, .aFX, .bFX, .aFY, .bFY, .aFK, .bFK, .aZC, .aIC, .aTC, .bZC, .aZX, .aIX, .aTX, .bZX,
   .aZY, .aIY, .aTY, .bZY, .aZK, .aIK, .aTK, .bZK, .aZPC, .aIPC, .aTPC, .bZPC, .aZPX, .aIPX,
   .aTPX, .bZPX, .aZPY, .aIPY, .aTPY, .bZPY, .aZQB, .aIQB, .aTQB, .bZQB, .aZQC, .aIQC, .aTQC, .bZQC]

/-- Every vertex occurs in the enumeration. -/
theorem mem_vertices (v : Vertex) : v ∈ vertices := by
  cases v <;> decide

/-- The finite vertex set for Table 1. -/
instance : Fintype Vertex := Fintype.ofList vertices mem_vertices

def tailV : Wire → Vertex
  | .C | .X | .EY | .EK | .EPC | .EPX | .PY | .QB | .QC => .sL
  | .EC | .EX | .Y | .K | .PC | .PX | .EPY | .EQB | .EQC => .sR
  | .A => .aA
  | .B => .aB
  | .U => .aU
  | .V | .J => .aV
  | .W => .aW
  | .FC => .aFC
  | .FX => .aFX
  | .FY => .aFY
  | .FK => .aFK
  | .ZC => .aZC
  | .IC => .aIC
  | .TC => .aTC
  | .ZX => .aZX
  | .IX => .aIX
  | .TX => .aTX
  | .ZY => .aZY
  | .IY => .aIY
  | .TY => .aTY
  | .ZK => .aZK
  | .IK => .aIK
  | .TK => .aTK
  | .ZPC => .aZPC
  | .IPC => .aIPC
  | .TPC => .aTPC
  | .ZPX => .aZPX
  | .IPX => .aIPX
  | .TPX => .aTPX
  | .ZPY => .aZPY
  | .IPY => .aIPY
  | .TPY => .aTPY
  | .ZQB => .aZQB
  | .IQB => .aIQB
  | .TQB => .aTQB
  | .ZQC => .aZQC
  | .IQC => .aIQC
  | .TQC => .aTQC

def headV : Wire → Vertex
  | .C => .vC
  | .EC => .vEC
  | .X => .vX
  | .EX => .vEX
  | .Y => .vY
  | .EY => .vEY
  | .K => .vK
  | .EK => .vEK
  | .PC => .vPC
  | .EPC => .vEPC
  | .PX => .vPX
  | .EPX => .vEPX
  | .PY => .vPY
  | .EPY => .vEPY
  | .QB => .vQB
  | .EQB => .vEQB
  | .QC => .vQC
  | .EQC => .vEQC
  | .A => .bA
  | .B => .bB
  | .U => .bU
  | .V => .bV
  | .W => .bW
  | .FC => .bFC
  | .FX => .bFX
  | .FY => .bFY
  | .FK => .bFK
  | .ZC => .bZC
  | .IC | .IX | .TY | .TK | .TPC | .TPX | .IPY | .IQB | .IQC => .tL
  | .TC | .TX | .IY | .IK | .IPC | .IPX | .TPY | .TQB | .TQC => .tR
  | .ZX => .bZX
  | .ZY => .bZY
  | .ZK => .bZK
  | .ZPC => .bZPC
  | .ZPX => .bZPX
  | .ZPY => .bZPY
  | .ZQB => .bZQB
  | .ZQC => .bZQC
  | .J => .aA

def width : Wire → ℕ
  | .C | .EC | .K | .EK | .PC | .EPC | .QB | .EQB | .QC | .EQC | .B | .W | .FC | .FK | .ZC | .IC | .TC | .ZK | .IK | .TK | .ZPC | .IPC | .TPC | .ZQB | .IQB | .TQB | .ZQC | .IQC | .TQC => 24
  | .X | .EX | .Y | .EY | .PX | .EPX | .PY | .EPY | .U | .FX | .FY | .ZX | .IX | .TX | .ZY | .IY | .TY | .ZPX | .IPX | .TPX | .ZPY | .IPY | .TPY => 12
  | .A => 26
  | .V => 21
  | .J => 0

def parents : Wire → List Wire
  | .C | .EC | .X | .EX | .Y | .EY | .K | .EK | .PC | .EPC | .PX | .EPX | .PY | .EPY | .QB | .EQB | .QC | .EQC => []
  | .A => [.C, .X, .J]
  | .B => [.C, .Y]
  | .U => [.C, .X, .Y]
  | .V | .J => [.X, .Y]
  | .W => [.C, .X, .Y, .K]
  | .FC => [.A, .B, .PC]
  | .FX => [.A, .B, .PX]
  | .FY => [.A, .B, .PY]
  | .FK => [.W, .A, .U, .QB, .QC]
  | .ZC => [.FC, .PC, .EC]
  | .IC => [.ZC, .EC]
  | .TC => [.ZC, .C]
  | .ZX => [.FX, .PX, .EX]
  | .IX => [.ZX, .EX]
  | .TX => [.ZX, .X]
  | .ZY => [.FY, .PY, .EY]
  | .IY => [.ZY, .EY]
  | .TY => [.ZY, .Y]
  | .ZK => [.FK, .QB, .QC, .EK]
  | .IK => [.ZK, .EK]
  | .TK => [.ZK, .K]
  | .ZPC => [.FC, .W, .X, .Y, .K, .EPC]
  | .IPC => [.ZPC, .EPC]
  | .TPC => [.ZPC, .PC]
  | .ZPX => [.FX, .W, .C, .Y, .K, .EPX]
  | .IPX => [.ZPX, .EPX]
  | .TPX => [.ZPX, .PX]
  | .ZPY => [.FY, .W, .C, .X, .K, .EPY]
  | .IPY => [.ZPY, .EPY]
  | .TPY => [.ZPY, .PY]
  | .ZQB => [.FK, .QC, .W, .B, .U, .EQB]
  | .IQB => [.ZQB, .EQB]
  | .TQB => [.ZQB, .QB]
  | .ZQC => [.FK, .QB, .W, .C, .V, .EQC]
  | .IQC => [.ZQC, .EQC]
  | .TQC => [.ZQC, .QC]

def layer (aug : Bool) : Vertex → ℕ
  | .sL | .sR => 0
  | .tL | .tR => 9 + aug.toNat
  | .vC | .vEC | .vX | .vEX | .vY | .vEY | .vK | .vEK | .vPC | .vEPC | .vPX | .vEPX | .vPY | .vEPY | .vQB | .vEQB | .vQC | .vEQC => 1
  | .aA => 2 + aug.toNat
  | .bA | .bB | .bU | .bV | .bW => 3 + aug.toNat
  | .aB | .aU | .aV | .aW => 2
  | .aFC | .aFX | .aFY | .aFK => 4 + aug.toNat
  | .bFC | .bFX | .bFY | .bFK => 5 + aug.toNat
  | .aZC | .aZX | .aZY | .aZK | .aZPC | .aZPX | .aZPY | .aZQB | .aZQC => 6 + aug.toNat
  | .aIC | .aTC | .aIX | .aTX | .aIY | .aTY | .aIK | .aTK | .aIPC | .aTPC | .aIPX | .aTPX | .aIPY | .aTPY | .aIQB | .aTQB | .aIQC | .aTQC => 8 + aug.toNat
  | .bZC | .bZX | .bZY | .bZK | .bZPC | .bZPX | .bZPY | .bZQB | .bZQC => 7 + aug.toNat

structure Arc where
  tail : Vertex
  head : Vertex
  bits : ℕ
  deriving DecidableEq

def mainArc (w : Wire) : Arc := ⟨tailV w, headV w, width w⟩

def fan (w : Wire) : List Arc :=
  ((parents w).filter (· != .J)).map fun u => ⟨headV u, tailV w, width u⟩

def oldWires : List Wire :=
  [.C, .EC, .X, .EX, .Y, .EY, .K, .EK, .PC, .EPC, .PX, .EPX, .PY, .EPY, .QB, .EQB, .QC, .EQC, .A, .B, .U, .V, .W, .FC, .FX, .FY, .FK, .ZC, .IC, .TC, .ZX, .IX, .TX, .ZY, .IY, .TY, .ZK, .IK, .TK, .ZPC, .IPC, .TPC, .ZPX, .IPX, .TPX, .ZPY, .IPY, .TPY, .ZQB, .IQB, .TQB, .ZQC, .IQC, .TQC]

def base : List Arc := oldWires.flatMap fun w => mainArc w :: fan w

/-- The special arc has a real capacity supplied separately by η. -/
def graph (aug : Bool) : List Arc := if aug then mainArc .J :: base else base

inductive Walk (aug : Bool) : Vertex → Vertex → ℕ → Prop
  | start (v) : Walk aug v v 0
  | step {a b c k} (e : Arc) (he : e ∈ graph aug) (ha : e.tail = a)
      (hb : e.head = b) (h : Walk aug b c k) : Walk aug a c (k+1)

def sinkL : List Wire := [.IC, .IX, .TY, .TK, .TPC, .TPX, .IPY, .IQB, .IQC]
def sinkR : List Wire := [.TC, .TX, .IY, .IK, .IPC, .IPX, .TPY, .TQB, .TQC]
def portL : List Wire := [.C, .X, .EY, .EK, .EPC, .EPX, .PY, .QB, .QC]
def portR : List Wire := [.EC, .EX, .Y, .K, .PC, .PX, .EPY, .EQB, .EQC]

def pack {Ω : Type} (v : Wire → Var Ω) : List Wire → Var Ω
  | [] => ⊥
  | [w] => v w
  | w :: u :: l => v w ⊔ pack v (u :: l)

def input {L R : Type} (v : Wire → Var (L × R)) (w : Wire) : Var (L × R) :=
  match tailV w with
  | .sL => obs Prod.fst
  | .sR => obs Prod.snd
  | _ => pack v (parents w)

noncomputable def budget (η : ℝ) (n : ℕ) (w : Wire) : ℕ :=
  if w = .J then ⌊((2 : ℕ) : ℝ) ^ (η * n)⌋₊ else 2 ^ (width w * n)

/-- A word is any function of its inputs with a finite alphabet.
A relay can transmit the whole word to each child. -/
structure Program (L R : Type) (η : ℝ) (n : ℕ) where
  v : Wire → Var (L × R)
  size : ∀ w, Fits (v w) (budget η n w)
  rule : ∀ w, v w ≤ input v w

/-- Equivalent semantics with separate arbitrary recodings on the relay
edges. An index (w,u) names the copy from head u to encoder w. -/
def Physical {L R : Type} (η : ℝ) (n : ℕ) (v : Wire → Var (L × R)) : Prop :=
  (∀ w, Fits (v w) (budget η n w)) ∧
  ∃ copy : Wire → Wire → Var (L × R),
    (∀ w u, copy w u ≤ v u ∧ Fits (copy w u) (budget η n u)) ∧
    (∀ w, copy w .J = v .J) ∧ copy .J = copy .V ∧
    ∀ w, v w ≤ input (copy w) w

/-- Each decoder is an arbitrary local function. -/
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

def exactCode (c : Block η n) : Prop :=
  ∀ m, c.left m = m.1 ∧ c.right m = m.2

def failed (c : Block η n) (m : c.L × c.R) : Prop :=
  ¬(c.left m = m.1 ∧ c.right m = m.2)

noncomputable def err (c : Block η n) : ℝ :=
  open Classical in
  ((Finset.univ.filter (failed c)).card : ℝ) / Fintype.card (c.L × c.R)

noncomputable def rate (n k : ℕ) : ℝ := Real.logb ((2 : ℕ) : ℝ) k / n

noncomputable def delta (c : Block η n) : ℝ :=
  ((336 : ℕ) : ℝ) * n - Real.logb ((2 : ℕ) : ℝ) ((Fintype.card c.L : ℝ) * Fintype.card c.R)

/-- Arbitrarily long blocks at arbitrarily small simultaneous tolerances.
The diagonal choice ε = 1/(k+1), N = k+1 gives the sequence convention. -/
def supports (η : ℝ) (zero : Bool) (r : ℝ × ℝ) : Prop :=
  0 ≤ r.1 ∧ 0 ≤ r.2 ∧ ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, 0 < n ∧
    ∃ c : Block η n, (if zero then exactCode c else err c ≤ ε) ∧
      r.1 - ε ≤ rate n (Fintype.card c.L) ∧ r.2 - ε ≤ rate n (Fintype.card c.R)

def region (η : ℝ) (zero : Bool) : Set (ℝ × ℝ) := closure {r | supports η zero r}

def corner : ℝ × ℝ := (((168 : ℕ) : ℝ), ((168 : ℕ) : ℝ))

/-- One pair on a general finite directed network. -/
structure SingleNet where
  V : Type
  E : Type
  [fv : Fintype V]
  [fe : Fintype E]
  src : V
  dst : V
  tail : E → V
  head : E → V
  capacity : E → ℝ
  nonneg : ∀ e, 0 ≤ capacity e
  level : V → ℕ
  acyclic : ∀ e, level (tail e) < level (head e)

structure Single (G : SingleNet) (n : ℕ) where
  M : Type
  [fm : Fintype M]
  [nm : Nonempty M]
  A : G.E → Type
  [fa : ∀ e, Fintype (A e)]
  size : ∀ e, (Fintype.card (A e) : ℝ) ≤ (2 : ℝ) ^ (G.capacity e * n)
  send : ∀ e, M → A e
  rule : ∀ e x y, (G.tail e = G.src → x = y) →
    (∀ i, G.head i = G.tail e → send i x = send i y) → send e x = send e y
  read : M → M
  decode : ∀ x y, (G.dst = G.src → x = y) →
    (∀ i, G.head i = G.dst → send i x = send i y) → read x = read y

attribute [instance] Single.fm Single.nm Single.fa

noncomputable def success {G : SingleNet} (c : Single G n) : Finset c.M :=
  open Classical in Finset.univ.filter fun x => c.read x = x

def singleRegion (G : SingleNet) (zero : Bool) : Set ℝ :=
  closure {r | 0 ≤ r ∧ ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, 0 < n ∧
    ∃ c : Single G n, (if zero then ∀ x, c.read x = x else
      (1 - ε) * (Fintype.card c.M : ℝ) ≤ (success c).card) ∧
      r - ε ≤ rate n (Fintype.card c.M)}

/-- Fix all shared and private input-independent randomness together.
The law of the tape is only used to average finite-range errors.
Equal cardinalities allow arbitrary relabellings of each message set. -/
structure RandomBlock (η : ℝ) (n : ℕ) where
  Tape : Type
  [inh : Nonempty Tape]
  run : Tape → Block η n
  leftSize : ∀ a b, Fintype.card (run a).L = Fintype.card (run b).L
  rightSize : ∀ a b, Fintype.card (run a).R = Fintype.card (run b).R
  mean : (Tape → ℝ) → ℝ
  const : ∀ x, mean (fun _ => x) = x
  mono : Monotone mean

attribute [instance] RandomBlock.inh

noncomputable def tapeError (r : RandomBlock η n) : ℝ := r.mean fun a => err (r.run a)

def sums (η : ℝ) := (fun r : ℝ × ℝ => r.1 + r.2) '' region η true

noncomputable def sumCapacity (η : ℝ) := sSup (sums η)

end TwoUnicast.SpecDefs
