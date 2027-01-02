module

public import TwoUnicast.Field

@[expose] public section
noncomputable section
namespace TwoUnicast.Field
open SpecDefs Syndrome

instance vecFin (n : ℕ) : Fintype (VecGF8 n) := inferInstance
instance vecNE (n : ℕ) : Nonempty (VecGF8 n) := inferInstance
/-- Slots X,Y,C,K,P_C,P_X,P_Y,Q_B,Q_C in that order. Each sender
has its own copy, with the private value in every opposite slot. -/
abbrev Rest (n : ℕ) := Point n × Point n × Point n × VecGF8 n × VecGF8 n × Point n × Point n
abbrev Msg (n : ℕ) := VecGF8 n × VecGF8 n × Rest n
abbrev InputPair (n : ℕ) := Msg n × Msg n

lemma msgSize (n : ℕ) : Fintype.card (Msg n) = 2^(168*n) := by
  simp only [Msg, Rest, Point, Fintype.card_prod, card_vecGF8, ← pow_add]
  congr 1
  ring

variable {n N : ℕ} {η : ℝ} (p : Plan n)

def sC (m : InputPair n) : Point n :=
  m.1.2.2.1
def sEC (m : InputPair n) : Point n :=
  m.2.2.2.1
def sX (m : InputPair n) : VecGF8 n :=
  m.1.1
def sEX (m : InputPair n) : VecGF8 n :=
  m.2.1
def sY (m : InputPair n) : VecGF8 n :=
  m.2.2.1
def sEY (m : InputPair n) : VecGF8 n :=
  m.1.2.1
def sK (m : InputPair n) : Point n :=
  m.2.2.2.2.1
def sEK (m : InputPair n) : Point n :=
  m.1.2.2.2.1
def sPC (m : InputPair n) : Point n :=
  m.2.2.2.2.2.1
def sEPC (m : InputPair n) : Point n :=
  m.1.2.2.2.2.1
def sPX (m : InputPair n) : VecGF8 n :=
  m.2.2.2.2.2.2.1
def sEPX (m : InputPair n) : VecGF8 n :=
  m.1.2.2.2.2.2.1
def sPY (m : InputPair n) : VecGF8 n :=
  m.1.2.2.2.2.2.2.1
def sEPY (m : InputPair n) : VecGF8 n :=
  m.2.2.2.2.2.2.2.1
def sQB (m : InputPair n) : Point n :=
  m.1.2.2.2.2.2.2.2.1
def sEQB (m : InputPair n) : Point n :=
  m.2.2.2.2.2.2.2.2.1
def sQC (m : InputPair n) : Point n :=
  m.1.2.2.2.2.2.2.2.2
def sEQC (m : InputPair n) : Point n :=
  m.2.2.2.2.2.2.2.2.2
def sJ (m : InputPair n) : p.Idx :=
  p.pick (sX m) (sY m)
def sA (m : InputPair n) : PointA p :=
  makeA p (sC m) (sX m) (sJ p m)
def sB (m : InputPair n) : Point n :=
  makeB (sC m) (sY m)
def sU (m : InputPair n) : VecGF8 n :=
  d (sC m) (move p (sX m) (sY m)) (sY m)
def sV (m : InputPair n) : Pairs n :=
  packPairs (move p (sX m) (sY m)) (sY m)
def sW (m : InputPair n) : KeyW p :=
  makeW p (sC m) (sX m) (sY m) (sK m)
def sFC (m : InputPair n) : Point n :=
  (primary p (sA p m) (sB m)).1 + (sPC m)
def sFX (m : InputPair n) : VecGF8 n :=
  (primary p (sA p m) (sB m)).2.1 + (sPX m)
def sFY (m : InputPair n) : VecGF8 n :=
  (primary p (sA p m) (sB m)).2.2 + (sPY m)
def sFK (m : InputPair n) : Point n :=
  keyA p (sW p m) (sA p m) (sU p m) + (sQB m) + (sQC m)
def sZC (m : InputPair n) : Point n :=
  (sFC p m) - (sPC m) + (sEC m)
def sIC (m : InputPair n) : Point n :=
  (sZC p m) - (sEC m)
def sTC (m : InputPair n) : Point n :=
  (sZC p m) - (sC m)
def sZX (m : InputPair n) : VecGF8 n :=
  (sFX p m) - (sPX m) + (sEX m)
def sIX (m : InputPair n) : VecGF8 n :=
  (sZX p m) - (sEX m)
def sTX (m : InputPair n) : VecGF8 n :=
  (sZX p m) - (sX m)
def sZY (m : InputPair n) : VecGF8 n :=
  (sFY p m) - (sPY m) + (sEY m)
def sIY (m : InputPair n) : VecGF8 n :=
  (sZY p m) - (sEY m)
def sTY (m : InputPair n) : VecGF8 n :=
  (sZY p m) - (sY m)
def sZK (m : InputPair n) : Point n :=
  (sFK p m) - (sQC m) - (sQB m) + (sEK m)
def sIK (m : InputPair n) : Point n :=
  (sZK p m) - (sEK m)
def sTK (m : InputPair n) : Point n :=
  (sZK p m) - (sK m)
def sZPC (m : InputPair n) : Point n :=
  (sFC p m) - recoverC p (sW p m) (sX m) (sY m) (sK m) + (sEPC m)
def sIPC (m : InputPair n) : Point n :=
  (sZPC p m) - (sEPC m)
def sTPC (m : InputPair n) : Point n :=
  (sZPC p m) - (sPC m)
def sZPX (m : InputPair n) : VecGF8 n :=
  (sFX p m) - recoverX p (sW p m) (sC m) (sY m) (sK m) + (sEPX m)
def sIPX (m : InputPair n) : VecGF8 n :=
  (sZPX p m) - (sEPX m)
def sTPX (m : InputPair n) : VecGF8 n :=
  (sZPX p m) - (sPX m)
def sZPY (m : InputPair n) : VecGF8 n :=
  (sFY p m) - recoverY p (sW p m) (sC m) (sX m) (sK m) + (sEPY m)
def sIPY (m : InputPair n) : VecGF8 n :=
  (sZPY p m) - (sEPY m)
def sTPY (m : InputPair n) : VecGF8 n :=
  (sZPY p m) - (sPY m)
def sZQB (m : InputPair n) : Point n :=
  (sFK p m) - (sQC m) - keyB p (sW p m) (sB m) (sU p m) + (sEQB m)
def sIQB (m : InputPair n) : Point n :=
  (sZQB p m) - (sEQB m)
def sTQB (m : InputPair n) : Point n :=
  (sZQB p m) - (sQB m)
def sZQC (m : InputPair n) : Point n :=
  (sFK p m) - (sQB m) - keyC p (sW p m) (sC m) (sV p m) + (sEQC m)
def sIQC (m : InputPair n) : Point n :=
  (sZQC p m) - (sEQC m)
def sTQC (m : InputPair n) : Point n :=
  (sZQC p m) - (sQC m)

def value : Wire → Var (InputPair n)
  | .C => obs (sC)
  | .EC => obs (sEC)
  | .X => obs (sX)
  | .EX => obs (sEX)
  | .Y => obs (sY)
  | .EY => obs (sEY)
  | .K => obs (sK)
  | .EK => obs (sEK)
  | .PC => obs (sPC)
  | .EPC => obs (sEPC)
  | .PX => obs (sPX)
  | .EPX => obs (sEPX)
  | .PY => obs (sPY)
  | .EPY => obs (sEPY)
  | .QB => obs (sQB)
  | .EQB => obs (sEQB)
  | .QC => obs (sQC)
  | .EQC => obs (sEQC)
  | .A => obs (sA p)
  | .B => obs (sB)
  | .U => obs (sU p)
  | .V => obs (sV p)
  | .W => obs (sW p)
  | .FC => obs (sFC p)
  | .FX => obs (sFX p)
  | .FY => obs (sFY p)
  | .FK => obs (sFK p)
  | .ZC => obs (sZC p)
  | .IC => obs (sIC p)
  | .TC => obs (sTC p)
  | .ZX => obs (sZX p)
  | .IX => obs (sIX p)
  | .TX => obs (sTX p)
  | .ZY => obs (sZY p)
  | .IY => obs (sIY p)
  | .TY => obs (sTY p)
  | .ZK => obs (sZK p)
  | .IK => obs (sIK p)
  | .TK => obs (sTK p)
  | .ZPC => obs (sZPC p)
  | .IPC => obs (sIPC p)
  | .TPC => obs (sTPC p)
  | .ZPX => obs (sZPX p)
  | .IPX => obs (sIPX p)
  | .TPX => obs (sTPX p)
  | .ZPY => obs (sZPY p)
  | .IPY => obs (sIPY p)
  | .TPY => obs (sTPY p)
  | .ZQB => obs (sZQB p)
  | .IQB => obs (sIQB p)
  | .TQB => obs (sTQB p)
  | .ZQC => obs (sZQC p)
  | .IQC => obs (sIQC p)
  | .TQC => obs (sTQC p)
  | .J => obs (sJ p)

lemma via {A Ω : Type} [Fintype A] {k : ℕ} (g : Ω → A) (h : Fintype.card A ≤ k) :
    Fits (obs g) k := ⟨A,inferInstance,g,rfl,h⟩

lemma fits (e : Enough p η N) (w : Wire) :
    Fits (value p w) (budget η N w) := by
  have grow (k : ℕ) : (2:ℕ)^(k*n) ≤ 2^(k*N) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ e.1)
  have short := (card_vecGF8 n).le.trans (grow 12)
  have long := (cardPoint n).le.trans (grow 24)
  have pair := (cardPairs n).trans (grow 21)
  have idx := e.2.1
  have pt := (cardA p).le.trans e.2.2.1
  have kw := (cardW p).le.trans e.2.2.2
  cases w with
  | C => exact via sC (by simpa only [budget, show (Wire.C = .J) = False by decide, ite_false, width] using long)
  | EC => exact via sEC (by simpa only [budget, show (Wire.EC = .J) = False by decide, ite_false, width] using long)
  | X => exact via sX (by simpa only [budget, show (Wire.X = .J) = False by decide, ite_false, width] using short)
  | EX => exact via sEX (by simpa only [budget, show (Wire.EX = .J) = False by decide, ite_false, width] using short)
  | Y => exact via sY (by simpa only [budget, show (Wire.Y = .J) = False by decide, ite_false, width] using short)
  | EY => exact via sEY (by simpa only [budget, show (Wire.EY = .J) = False by decide, ite_false, width] using short)
  | K => exact via sK (by simpa only [budget, show (Wire.K = .J) = False by decide, ite_false, width] using long)
  | EK => exact via sEK (by simpa only [budget, show (Wire.EK = .J) = False by decide, ite_false, width] using long)
  | PC => exact via sPC (by simpa only [budget, show (Wire.PC = .J) = False by decide, ite_false, width] using long)
  | EPC => exact via sEPC (by simpa only [budget, show (Wire.EPC = .J) = False by decide, ite_false, width] using long)
  | PX => exact via sPX (by simpa only [budget, show (Wire.PX = .J) = False by decide, ite_false, width] using short)
  | EPX => exact via sEPX (by simpa only [budget, show (Wire.EPX = .J) = False by decide, ite_false, width] using short)
  | PY => exact via sPY (by simpa only [budget, show (Wire.PY = .J) = False by decide, ite_false, width] using short)
  | EPY => exact via sEPY (by simpa only [budget, show (Wire.EPY = .J) = False by decide, ite_false, width] using short)
  | QB => exact via sQB (by simpa only [budget, show (Wire.QB = .J) = False by decide, ite_false, width] using long)
  | EQB => exact via sEQB (by simpa only [budget, show (Wire.EQB = .J) = False by decide, ite_false, width] using long)
  | QC => exact via sQC (by simpa only [budget, show (Wire.QC = .J) = False by decide, ite_false, width] using long)
  | EQC => exact via sEQC (by simpa only [budget, show (Wire.EQC = .J) = False by decide, ite_false, width] using long)
  | A => exact via (sA p) (by simpa only [budget, show (Wire.A = .J) = False by decide, ite_false, width] using pt)
  | B => exact via (sB) (by simpa only [budget, show (Wire.B = .J) = False by decide, ite_false, width] using long)
  | U => exact via (sU p) (by simpa only [budget, show (Wire.U = .J) = False by decide, ite_false, width] using short)
  | V => exact via (sV p) (by simpa only [budget, show (Wire.V = .J) = False by decide, ite_false, width] using pair)
  | W => exact via (sW p) (by simpa only [budget, show (Wire.W = .J) = False by decide, ite_false, width] using kw)
  | FC => exact via (sFC p) (by simpa only [budget, show (Wire.FC = .J) = False by decide, ite_false, width] using long)
  | FX => exact via (sFX p) (by simpa only [budget, show (Wire.FX = .J) = False by decide, ite_false, width] using short)
  | FY => exact via (sFY p) (by simpa only [budget, show (Wire.FY = .J) = False by decide, ite_false, width] using short)
  | FK => exact via (sFK p) (by simpa only [budget, show (Wire.FK = .J) = False by decide, ite_false, width] using long)
  | ZC => exact via (sZC p) (by simpa only [budget, show (Wire.ZC = .J) = False by decide, ite_false, width] using long)
  | IC => exact via (sIC p) (by simpa only [budget, show (Wire.IC = .J) = False by decide, ite_false, width] using long)
  | TC => exact via (sTC p) (by simpa only [budget, show (Wire.TC = .J) = False by decide, ite_false, width] using long)
  | ZX => exact via (sZX p) (by simpa only [budget, show (Wire.ZX = .J) = False by decide, ite_false, width] using short)
  | IX => exact via (sIX p) (by simpa only [budget, show (Wire.IX = .J) = False by decide, ite_false, width] using short)
  | TX => exact via (sTX p) (by simpa only [budget, show (Wire.TX = .J) = False by decide, ite_false, width] using short)
  | ZY => exact via (sZY p) (by simpa only [budget, show (Wire.ZY = .J) = False by decide, ite_false, width] using short)
  | IY => exact via (sIY p) (by simpa only [budget, show (Wire.IY = .J) = False by decide, ite_false, width] using short)
  | TY => exact via (sTY p) (by simpa only [budget, show (Wire.TY = .J) = False by decide, ite_false, width] using short)
  | ZK => exact via (sZK p) (by simpa only [budget, show (Wire.ZK = .J) = False by decide, ite_false, width] using long)
  | IK => exact via (sIK p) (by simpa only [budget, show (Wire.IK = .J) = False by decide, ite_false, width] using long)
  | TK => exact via (sTK p) (by simpa only [budget, show (Wire.TK = .J) = False by decide, ite_false, width] using long)
  | ZPC => exact via (sZPC p) (by simpa only [budget, show (Wire.ZPC = .J) = False by decide, ite_false, width] using long)
  | IPC => exact via (sIPC p) (by simpa only [budget, show (Wire.IPC = .J) = False by decide, ite_false, width] using long)
  | TPC => exact via (sTPC p) (by simpa only [budget, show (Wire.TPC = .J) = False by decide, ite_false, width] using long)
  | ZPX => exact via (sZPX p) (by simpa only [budget, show (Wire.ZPX = .J) = False by decide, ite_false, width] using short)
  | IPX => exact via (sIPX p) (by simpa only [budget, show (Wire.IPX = .J) = False by decide, ite_false, width] using short)
  | TPX => exact via (sTPX p) (by simpa only [budget, show (Wire.TPX = .J) = False by decide, ite_false, width] using short)
  | ZPY => exact via (sZPY p) (by simpa only [budget, show (Wire.ZPY = .J) = False by decide, ite_false, width] using short)
  | IPY => exact via (sIPY p) (by simpa only [budget, show (Wire.IPY = .J) = False by decide, ite_false, width] using short)
  | TPY => exact via (sTPY p) (by simpa only [budget, show (Wire.TPY = .J) = False by decide, ite_false, width] using short)
  | ZQB => exact via (sZQB p) (by simpa only [budget, show (Wire.ZQB = .J) = False by decide, ite_false, width] using long)
  | IQB => exact via (sIQB p) (by simpa only [budget, show (Wire.IQB = .J) = False by decide, ite_false, width] using long)
  | TQB => exact via (sTQB p) (by simpa only [budget, show (Wire.TQB = .J) = False by decide, ite_false, width] using long)
  | ZQC => exact via (sZQC p) (by simpa only [budget, show (Wire.ZQC = .J) = False by decide, ite_false, width] using long)
  | IQC => exact via (sIQC p) (by simpa only [budget, show (Wire.IQC = .J) = False by decide, ite_false, width] using long)
  | TQC => exact via (sTQC p) (by simpa only [budget, show (Wire.TQC = .J) = False by decide, ite_false, width] using long)
  | J => exact via (sJ p) idx

lemma byLeft {A B : Type} (g : A → B) : obs (fun z : A × A => g z.1) ≤ obs Prod.fst :=
  dep.mpr fun _ _ e => sameObs.mpr (congrArg g e)
lemma byRight {A B : Type} (g : A → B) : obs (fun z : A × A => g z.2) ≤ obs Prod.snd :=
  dep.mpr fun _ _ e => sameObs.mpr (congrArg g e)

lemma localRule (w : Wire) : value p w ≤ input (value p) w := by
  cases w with
  | C => exact byLeft (fun a : Msg n => a.2.2.1)
  | EC => exact byRight (fun a : Msg n => a.2.2.1)
  | X => exact byLeft (fun a : Msg n => a.1)
  | EX => exact byRight (fun a : Msg n => a.1)
  | Y => exact byRight (fun a : Msg n => a.2.1)
  | EY => exact byLeft (fun a : Msg n => a.2.1)
  | K => exact byRight (fun a : Msg n => a.2.2.2.1)
  | EK => exact byLeft (fun a : Msg n => a.2.2.2.1)
  | PC => exact byRight (fun a : Msg n => a.2.2.2.2.1)
  | EPC => exact byLeft (fun a : Msg n => a.2.2.2.2.1)
  | PX => exact byRight (fun a : Msg n => a.2.2.2.2.2.1)
  | EPX => exact byLeft (fun a : Msg n => a.2.2.2.2.2.1)
  | PY => exact byLeft (fun a : Msg n => a.2.2.2.2.2.2.1)
  | EPY => exact byRight (fun a : Msg n => a.2.2.2.2.2.2.1)
  | QB => exact byLeft (fun a : Msg n => a.2.2.2.2.2.2.2.1)
  | EQB => exact byRight (fun a : Msg n => a.2.2.2.2.2.2.2.1)
  | QC => exact byLeft (fun a : Msg n => a.2.2.2.2.2.2.2.2)
  | EQC => exact byRight (fun a : Msg n => a.2.2.2.2.2.2.2.2)
  | A =>
    apply dep.mpr
    intro a b e
    simp only [input, tailV, parents, pack, value, sameObs, joinSame] at e ⊢
    obtain ⟨hC, hX, hJ⟩ := e
    unfold sA
    rw [hC, hX, hJ]
  | B =>
    apply dep.mpr
    intro a b e
    simp only [input, tailV, parents, pack, value, sameObs, joinSame] at e ⊢
    obtain ⟨hC, hY⟩ := e
    unfold sB
    rw [hC, hY]
  | U =>
    apply dep.mpr
    intro a b e
    simp only [input, tailV, parents, pack, value, sameObs, joinSame] at e ⊢
    obtain ⟨hC, hX, hY⟩ := e
    unfold sU
    rw [hC, hX, hY]
  | V =>
    apply dep.mpr
    intro a b e
    simp only [input, tailV, parents, pack, value, sameObs, joinSame] at e ⊢
    obtain ⟨hX, hY⟩ := e
    unfold sV
    rw [hX, hY]
  | W =>
    apply dep.mpr
    intro a b e
    simp only [input, tailV, parents, pack, value, sameObs, joinSame] at e ⊢
    obtain ⟨hC, hX, hY, hK⟩ := e
    unfold sW
    rw [hC, hX, hY, hK]
  | FC =>
    apply dep.mpr
    intro a b e
    simp only [input, tailV, parents, pack, value, sameObs, joinSame] at e ⊢
    obtain ⟨hA, hB, hPC⟩ := e
    unfold sFC
    rw [hA, hB, hPC]
  | FX =>
    apply dep.mpr
    intro a b e
    simp only [input, tailV, parents, pack, value, sameObs, joinSame] at e ⊢
    obtain ⟨hA, hB, hPX⟩ := e
    unfold sFX
    rw [hA, hB, hPX]
  | FY =>
    apply dep.mpr
    intro a b e
    simp only [input, tailV, parents, pack, value, sameObs, joinSame] at e ⊢
    obtain ⟨hA, hB, hPY⟩ := e
    unfold sFY
    rw [hA, hB, hPY]
  | FK =>
    apply dep.mpr
    intro a b e
    simp only [input, tailV, parents, pack, value, sameObs, joinSame] at e ⊢
    obtain ⟨hW, hA, hU, hQB, hQC⟩ := e
    unfold sFK
    rw [hW, hA, hU, hQB, hQC]
  | ZC =>
    apply dep.mpr
    intro a b e
    simp only [input, tailV, parents, pack, value, sameObs, joinSame] at e ⊢
    obtain ⟨hFC, hPC, hEC⟩ := e
    unfold sZC
    rw [hFC, hPC, hEC]
  | IC =>
    apply dep.mpr
    intro a b e
    simp only [input, tailV, parents, pack, value, sameObs, joinSame] at e ⊢
    obtain ⟨hZC, hEC⟩ := e
    unfold sIC
    rw [hZC, hEC]
  | TC =>
    apply dep.mpr
    intro a b e
    simp only [input, tailV, parents, pack, value, sameObs, joinSame] at e ⊢
    obtain ⟨hZC, hC⟩ := e
    unfold sTC
    rw [hZC, hC]
  | ZX =>
    apply dep.mpr
    intro a b e
    simp only [input, tailV, parents, pack, value, sameObs, joinSame] at e ⊢
    obtain ⟨hFX, hPX, hEX⟩ := e
    unfold sZX
    rw [hFX, hPX, hEX]
  | IX =>
    apply dep.mpr
    intro a b e
    simp only [input, tailV, parents, pack, value, sameObs, joinSame] at e ⊢
    obtain ⟨hZX, hEX⟩ := e
    unfold sIX
    rw [hZX, hEX]
  | TX =>
    apply dep.mpr
    intro a b e
    simp only [input, tailV, parents, pack, value, sameObs, joinSame] at e ⊢
    obtain ⟨hZX, hX⟩ := e
    unfold sTX
    rw [hZX, hX]
  | ZY =>
    apply dep.mpr
    intro a b e
    simp only [input, tailV, parents, pack, value, sameObs, joinSame] at e ⊢
    obtain ⟨hFY, hPY, hEY⟩ := e
    unfold sZY
    rw [hFY, hPY, hEY]
  | IY =>
    apply dep.mpr
    intro a b e
    simp only [input, tailV, parents, pack, value, sameObs, joinSame] at e ⊢
    obtain ⟨hZY, hEY⟩ := e
    unfold sIY
    rw [hZY, hEY]
  | TY =>
    apply dep.mpr
    intro a b e
    simp only [input, tailV, parents, pack, value, sameObs, joinSame] at e ⊢
    obtain ⟨hZY, hY⟩ := e
    unfold sTY
    rw [hZY, hY]
  | ZK =>
    apply dep.mpr
    intro a b e
    simp only [input, tailV, parents, pack, value, sameObs, joinSame] at e ⊢
    obtain ⟨hFK, hQB, hQC, hEK⟩ := e
    unfold sZK
    rw [hFK, hQB, hQC, hEK]
  | IK =>
    apply dep.mpr
    intro a b e
    simp only [input, tailV, parents, pack, value, sameObs, joinSame] at e ⊢
    obtain ⟨hZK, hEK⟩ := e
    unfold sIK
    rw [hZK, hEK]
  | TK =>
    apply dep.mpr
    intro a b e
    simp only [input, tailV, parents, pack, value, sameObs, joinSame] at e ⊢
    obtain ⟨hZK, hK⟩ := e
    unfold sTK
    rw [hZK, hK]
  | ZPC =>
    apply dep.mpr
    intro a b e
    simp only [input, tailV, parents, pack, value, sameObs, joinSame] at e ⊢
    obtain ⟨hFC, hW, hX, hY, hK, hEPC⟩ := e
    unfold sZPC
    rw [hFC, hW, hX, hY, hK, hEPC]
  | IPC =>
    apply dep.mpr
    intro a b e
    simp only [input, tailV, parents, pack, value, sameObs, joinSame] at e ⊢
    obtain ⟨hZPC, hEPC⟩ := e
    unfold sIPC
    rw [hZPC, hEPC]
  | TPC =>
    apply dep.mpr
    intro a b e
    simp only [input, tailV, parents, pack, value, sameObs, joinSame] at e ⊢
    obtain ⟨hZPC, hPC⟩ := e
    unfold sTPC
    rw [hZPC, hPC]
  | ZPX =>
    apply dep.mpr
    intro a b e
    simp only [input, tailV, parents, pack, value, sameObs, joinSame] at e ⊢
    obtain ⟨hFX, hW, hC, hY, hK, hEPX⟩ := e
    unfold sZPX
    rw [hFX, hW, hC, hY, hK, hEPX]
  | IPX =>
    apply dep.mpr
    intro a b e
    simp only [input, tailV, parents, pack, value, sameObs, joinSame] at e ⊢
    obtain ⟨hZPX, hEPX⟩ := e
    unfold sIPX
    rw [hZPX, hEPX]
  | TPX =>
    apply dep.mpr
    intro a b e
    simp only [input, tailV, parents, pack, value, sameObs, joinSame] at e ⊢
    obtain ⟨hZPX, hPX⟩ := e
    unfold sTPX
    rw [hZPX, hPX]
  | ZPY =>
    apply dep.mpr
    intro a b e
    simp only [input, tailV, parents, pack, value, sameObs, joinSame] at e ⊢
    obtain ⟨hFY, hW, hC, hX, hK, hEPY⟩ := e
    unfold sZPY
    rw [hFY, hW, hC, hX, hK, hEPY]
  | IPY =>
    apply dep.mpr
    intro a b e
    simp only [input, tailV, parents, pack, value, sameObs, joinSame] at e ⊢
    obtain ⟨hZPY, hEPY⟩ := e
    unfold sIPY
    rw [hZPY, hEPY]
  | TPY =>
    apply dep.mpr
    intro a b e
    simp only [input, tailV, parents, pack, value, sameObs, joinSame] at e ⊢
    obtain ⟨hZPY, hPY⟩ := e
    unfold sTPY
    rw [hZPY, hPY]
  | ZQB =>
    apply dep.mpr
    intro a b e
    simp only [input, tailV, parents, pack, value, sameObs, joinSame] at e ⊢
    obtain ⟨hFK, hQC, hW, hB, hU, hEQB⟩ := e
    unfold sZQB
    rw [hFK, hQC, hW, hB, hU, hEQB]
  | IQB =>
    apply dep.mpr
    intro a b e
    simp only [input, tailV, parents, pack, value, sameObs, joinSame] at e ⊢
    obtain ⟨hZQB, hEQB⟩ := e
    unfold sIQB
    rw [hZQB, hEQB]
  | TQB =>
    apply dep.mpr
    intro a b e
    simp only [input, tailV, parents, pack, value, sameObs, joinSame] at e ⊢
    obtain ⟨hZQB, hQB⟩ := e
    unfold sTQB
    rw [hZQB, hQB]
  | ZQC =>
    apply dep.mpr
    intro a b e
    simp only [input, tailV, parents, pack, value, sameObs, joinSame] at e ⊢
    obtain ⟨hFK, hQB, hW, hC, hV, hEQC⟩ := e
    unfold sZQC
    rw [hFK, hQB, hW, hC, hV, hEQC]
  | IQC =>
    apply dep.mpr
    intro a b e
    simp only [input, tailV, parents, pack, value, sameObs, joinSame] at e ⊢
    obtain ⟨hZQC, hEQC⟩ := e
    unfold sIQC
    rw [hZQC, hEQC]
  | TQC =>
    apply dep.mpr
    intro a b e
    simp only [input, tailV, parents, pack, value, sameObs, joinSame] at e ⊢
    obtain ⟨hZQC, hQC⟩ := e
    unfold sTQC
    rw [hZQC, hQC]
  | J =>
    apply dep.mpr
    intro a b e
    simp only [input, tailV, parents, pack, value, sameObs, joinSame] at e ⊢
    obtain ⟨hX, hY⟩ := e
    unfold sJ
    rw [hX, hY]

def program (e : Enough p η N) : Program (Msg n) (Msg n) η N :=
  ⟨value p, fits p e, localRule p⟩

def decodeLeft (m : InputPair n) : Msg n :=
  (sIX p m, sTY p m, sIC p m, sTK p m, sTPC p m, sTPX p m, sIPY p m, sIQB p m, sIQC p m)

lemma localLeft : obs (decodeLeft p) ≤ pack (value p) sinkL := by
  apply dep.mpr
  intro a b h
  simp only [sinkL, pack, value, joinSame, sameObs] at h ⊢
  obtain ⟨hIC, hIX, hTY, hTK, hTPC, hTPX, hIPY, hIQB, hIQC⟩ := h
  unfold decodeLeft
  rw [hIC, hIX, hTY, hTK, hTPC, hTPX, hIPY, hIQB, hIQC]

def decodeRight (m : InputPair n) : Msg n :=
  (sTX p m, sIY p m, sTC p m, sIK p m, sIPC p m, sIPX p m, sTPY p m, sTQB p m, sTQC p m)

lemma localRight : obs (decodeRight p) ≤ pack (value p) sinkR := by
  apply dep.mpr
  intro a b h
  simp only [sinkR, pack, value, joinSame, sameObs] at h ⊢
  obtain ⟨hTC, hTX, hIY, hIK, hIPC, hIPX, hTPY, hTQB, hTQC⟩ := h
  unfold decodeRight
  rw [hTC, hTX, hIY, hIK, hIPC, hIPX, hTPY, hTQB, hTQC]


def build (e : Enough p η N) : Block η N where
  L := Msg n
  R := Msg n
  net := program p e
  left := decodeLeft p
  right := decodeRight p
  dl := localLeft p
  dr := localRight p

end TwoUnicast.Field
