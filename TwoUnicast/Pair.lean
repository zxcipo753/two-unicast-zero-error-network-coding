module

public import TwoUnicast.Rows

@[expose] public section
noncomputable section
namespace TwoUnicast.Net
open SpecDefs Law

/-- The nine rows of Table 1, indexed by the port being estimated. -/
inductive Label where
  | C | X | Y | K | PC | PX | PY | QB | QC

def target : Label → Wire
  | .C => .C
  | .X => .X
  | .Y => .Y
  | .K => .K
  | .PC => .PC
  | .PX => .PX
  | .PY => .PY
  | .QB => .QB
  | .QC => .QC

def sidePort : Label → Wire
  | .C => .EC
  | .X => .EX
  | .Y => .EY
  | .K => .EK
  | .PC => .EPC
  | .PX => .EPX
  | .PY => .EPY
  | .QB => .EQB
  | .QC => .EQC

def commonWire : Label → Wire
  | .C => .ZC
  | .X => .ZX
  | .Y => .ZY
  | .K => .ZK
  | .PC => .ZPC
  | .PX => .ZPX
  | .PY => .ZPY
  | .QB => .ZQB
  | .QC => .ZQC

def observation (i : Label) := (parents (commonWire i)).dropLast

def publicPorts : List Wire := [.C,.X,.Y,.K,.PC,.PX,.PY,.QB,.QC]
def visible : List Wire := [.A,.B,.U,.V,.W,.FC,.FX,.FY,.FK] ++ publicPorts

variable {n : ℕ} (c : Block 0 n)

def oppositeDeficit (i : Label) : ℝ :=
  ((168 : ℕ) : ℝ) * n - (μ c).H (if tailV (target i) = .sL then r c else l c)

lemma sourceSum : (μ c).H (l c) + (μ c).H (r c) = 336*n - delta c := by
  apply le_antisymm
  · have a := (μ c).H_obs (@Prod.fst c.L c.R)
    have b := (μ c).H_obs (@Prod.snd c.L c.R)
    unfold delta l r
    simp only [Nat.cast_ofNat]
    rw [Real.logb_mul (by positivity) (by positivity)]
    linarith only [a,b]
  · rw [← full]
    exact (μ c).split le_rfl

/-- No private port is needed to evaluate any of the observations. -/
lemma visibleBound : pack (v c) visible ≤ pack (v c) publicPorts := by
  let D := pack (v c) publicPorts
  have p (w) (hw : w ∈ publicPorts) : v c w ≤ D := pack_le.mp le_rfl _ hw
  have a : v c .A ≤ D := (aLocal c).trans (sup_le (p .C (by decide)) (p .X (by decide)))
  have b : v c .B ≤ D := (c.net.rule .B).trans (sup_le (p .C (by decide)) (p .Y (by decide)))
  have u : v c .U ≤ D := (c.net.rule .U).trans
    (sup_le (p .C (by decide)) (sup_le (p .X (by decide)) (p .Y (by decide))))
  have w : v c .W ≤ D := (c.net.rule .W).trans
    (sup_le (p .C (by decide)) (sup_le (p .X (by decide))
      (sup_le (p .Y (by decide)) (p .K (by decide)))))
  have fk : v c .FK ≤ D := (c.net.rule .FK).trans
    (sup_le w (sup_le a (sup_le u (sup_le (p .QB (by decide)) (p .QC (by decide))))))
  exact sup_le a (sup_le b (sup_le u (sup_le
    ((c.net.rule .V).trans (sup_le (p .X (by decide)) (p .Y (by decide)))) (sup_le w
    (sup_le ((c.net.rule .FC).trans (sup_le a (sup_le b (p .PC (by decide)))))
    (sup_le ((c.net.rule .FX).trans (sup_le a (sup_le b (p .PX (by decide)))))
    (sup_le ((c.net.rule .FY).trans (sup_le a (sup_le b (p .PY (by decide)))))
    (sup_le fk le_rfl))))))))

lemma withPort (h : exactCode c) (i : Label) :
    (μ c).cost (v c (target i)) (v c (sidePort i) ⊔ pack (v c) (observation i)) ≤ delta c := by
  have a : (μ c).cost (v c (target i)) (pack (v c) (parents (commonWire i))) ≤ delta c := by
    cases i
    · exact rowC c h
    · exact rowX c h
    · exact rowY c h
    · exact rowK c h
    · exact rowPC c h
    · exact rowPX c h
    · exact rowPY c h
    · exact rowQB c h
    · exact rowQC c h
  have e : pack (v c) (parents (commonWire i)) =
      v c (sidePort i) ⊔ pack (v c) (observation i) := by
    cases i <;> simp only [observation, commonWire, parents, sidePort, List.dropLast, pack] <;> ac_rfl
  rwa [e] at a

/-- Removing E costs at most the deficit of its owner. The other source is
kept intact, so its deficit cancels when bounding H(E | i,O). -/
lemma omitPort (h : exactCode c) (i : Label) :
    (μ c).cost (v c (target i)) (pack (v c) (observation i)) ≤
      delta c + oppositeDeficit c i := by
  let E := sidePort i
  let I := v c (target i)
  let O := pack (v c) (observation i)
  let S := if tailV (target i) = .sL then l c else r c
  let T := if tailV (target i) = .sL then r c else l c
  let s := if tailV (target i) = .sL then portL else portR
  let t := if tailV (target i) = .sL then portR else portL
  let D := S ⊔ pack (v c) (t.erase E)
  have hs : pack (v c) s ≤ S := by
    unfold s S
    split
    · exact leftPorts c
    · exact rightPorts c
  have ht : T ≤ pack (v c) t := by
    unfold t T
    split
    · exact identifyR c h
    · exact identifyL c h
  have ids : ∀ w ∈ publicPorts, w ∈ s ∨ w ∈ t.erase E := by
    cases i <;> decide
  have known : I ⊔ O ≤ D := by
    have sub : ∀ w ∈ target i :: observation i, w ∈ visible := by cases i <;> decide
    apply le_trans _ ((visibleBound c).trans (show pack (v c) publicPorts ≤ D from
      pack_le.mpr fun w hw => (ids w hw).elim
        (fun e => (pack_le.mp hs w e).trans le_sup_left)
        (fun e => (pack_le.mp (le_refl (pack (v c) (t.erase E))) w e).trans le_sup_right)))
    have get := pack_le.mp (le_refl (pack (v c) visible))
    exact sup_le (get _ (sub _ List.mem_cons_self))
      (pack_le.mpr fun w hw => get w (sub w (List.mem_cons_of_mem _ hw)))
  have recover : S ⊔ T ≤ v c E ⊔ D := by
    refine sup_le (le_sup_of_le_right le_sup_left) (ht.trans (pack_le.mpr ?_))
    intro w hw
    by_cases eq : w = E
    · subst w
      exact le_sup_left
    exact le_sup_of_le_right (le_sup_of_le_right
      (pack_le.mp (le_refl (pack (v c) (t.erase E))) w ((List.mem_erase_of_ne eq).mpr hw)))
  have size : ((t.erase E).map width).sum + width E = 168 := by cases i <;> decide
  have cap : (μ c).H (pack (v c) (t.erase E)) + (μ c).H (v c E) ≤ 168 * n := by
    have b := add_le_add (bits c (t.erase E) _ rfl) (bits c [E] (width E) (by simp))
    rw [← add_mul, ← Nat.cast_add, size, Nat.cast_ofNat] at b
    exact b
  have sum : (μ c).H (S ⊔ T) = (μ c).H S + (μ c).H T := by
    unfold S T
    split
    · rw [full, sourceSum]
    · rw [sup_comm, add_comm, full, sourceSum]
  have low := (μ c).less (A := v c E) (X := v c E) le_sup_left known
  have upper : (μ c).cost I (v c E ⊔ O) ≤ delta c := withPort c h i
  have chain : I ⊔ (v c E ⊔ O) = v c E ⊔ (I ⊔ O) := sup_left_comm _ _ _
  change (μ c).cost I O ≤ delta c + (168*n - (μ c).H T)
  unfold cost at low upper ⊢
  rw [chain] at upper
  linarith only [low,upper,sum,cap,(μ c).mono recover,
    (μ c).split (le_refl D), (μ c).split (le_refl (v c E ⊔ O))]

/-- Lemma 1, both inequalities on every row under the uniform product law. -/
theorem lemma1 : ∀ (n : ℕ) (b : Block 0 n), exactCode b → ∀ i : Label,
    (μ b).cost (v b (target i)) (v b (sidePort i) ⊔ pack (v b) (observation i)) ≤ delta b ∧
    (μ b).cost (v b (target i)) (pack (v b) (observation i)) ≤ delta b + oppositeDeficit b i :=
  fun _ b h i => ⟨withPort b h i, omitPort b h i⟩

end TwoUnicast.Net
