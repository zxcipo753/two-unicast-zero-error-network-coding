module

public import TwoUnicast.Wiring

@[expose] public section
noncomputable section
namespace TwoUnicast.Net
open SpecDefs Law
variable {n : ℕ} (c : Block 0 n) (h : exactCode c)

abbrev core := pack (v c) [.C, .X, .Y, .K]
abbrev extras := pack (v c) [.EC, .EX, .EY, .EK, .PC, .EPC, .PX, .EPX, .PY, .EPY, .QB, .EQB, .QC, .EQC]

lemma leftPorts : pack (v c) portL ≤ l c :=
  (sup_le (c.net.rule .C) (sup_le (c.net.rule .X) (sup_le (c.net.rule .EY) (sup_le (c.net.rule .EK) (sup_le (c.net.rule .EPC) (sup_le (c.net.rule .EPX) (sup_le (c.net.rule .PY) (sup_le (c.net.rule .QB) (c.net.rule .QC)))))))))

lemma rightPorts : pack (v c) portR ≤ r c :=
  (sup_le (c.net.rule .EC) (sup_le (c.net.rule .EX) (sup_le (c.net.rule .Y) (sup_le (c.net.rule .K) (sup_le (c.net.rule .PC) (sup_le (c.net.rule .PX) (sup_le (c.net.rule .EPY) (sup_le (c.net.rule .EQB) (c.net.rule .EQC)))))))))

include h

lemma together : l c ⊔ r c ≤ pack (v c) portL ⊔ pack (v c) portR := by
  let D := pack (v c) portL ⊔ pack (v c) portR
  have L (w) (hw : w ∈ portL) : v c w ≤ D := (pack_le.mp (le_refl (pack (v c) portL)) w hw).trans le_sup_left
  have R (w) (hw : w ∈ portR) : v c w ≤ D := (pack_le.mp (le_refl (pack (v c) portR)) w hw).trans le_sup_right
  have hJ : v c .J ≤ D := (c.net.rule .J).trans (sup_le (L .X (by decide)) (R .Y (by decide)))
  have hA : v c .A ≤ D := (c.net.rule .A).trans (sup_le (L .C (by decide)) (sup_le (L .X (by decide)) hJ))
  have hB : v c .B ≤ D := (c.net.rule .B).trans (sup_le (L .C (by decide)) (R .Y (by decide)))
  have hFC : v c .FC ≤ D := (c.net.rule .FC).trans (sup_le hA (sup_le hB (R .PC (by decide))))
  have hZC : v c .ZC ≤ D := (c.net.rule .ZC).trans (sup_le hFC (sup_le (R .PC (by decide)) (R .EC (by decide))))
  have hIC : v c .IC ≤ D := (c.net.rule .IC).trans (sup_le hZC (R .EC (by decide)))
  have hFX : v c .FX ≤ D := (c.net.rule .FX).trans (sup_le hA (sup_le hB (R .PX (by decide))))
  have hZX : v c .ZX ≤ D := (c.net.rule .ZX).trans (sup_le hFX (sup_le (R .PX (by decide)) (R .EX (by decide))))
  have hIX : v c .IX ≤ D := (c.net.rule .IX).trans (sup_le hZX (R .EX (by decide)))
  have hFY : v c .FY ≤ D := (c.net.rule .FY).trans (sup_le hA (sup_le hB (L .PY (by decide))))
  have hZY : v c .ZY ≤ D := (c.net.rule .ZY).trans (sup_le hFY (sup_le (L .PY (by decide)) (L .EY (by decide))))
  have hTY : v c .TY ≤ D := (c.net.rule .TY).trans (sup_le hZY (R .Y (by decide)))
  have hW : v c .W ≤ D := (c.net.rule .W).trans (sup_le (L .C (by decide)) (sup_le (L .X (by decide)) (sup_le (R .Y (by decide)) (R .K (by decide)))))
  have hU : v c .U ≤ D := (c.net.rule .U).trans (sup_le (L .C (by decide)) (sup_le (L .X (by decide)) (R .Y (by decide))))
  have hFK : v c .FK ≤ D := (c.net.rule .FK).trans (sup_le hW (sup_le hA (sup_le hU (sup_le (L .QB (by decide)) (L .QC (by decide))))))
  have hZK : v c .ZK ≤ D := (c.net.rule .ZK).trans (sup_le hFK (sup_le (L .QB (by decide)) (sup_le (L .QC (by decide)) (L .EK (by decide)))))
  have hTK : v c .TK ≤ D := (c.net.rule .TK).trans (sup_le hZK (R .K (by decide)))
  have hZPC : v c .ZPC ≤ D := (c.net.rule .ZPC).trans (sup_le hFC (sup_le hW (sup_le (L .X (by decide)) (sup_le (R .Y (by decide)) (sup_le (R .K (by decide)) (L .EPC (by decide)))))))
  have hTPC : v c .TPC ≤ D := (c.net.rule .TPC).trans (sup_le hZPC (R .PC (by decide)))
  have hZPX : v c .ZPX ≤ D := (c.net.rule .ZPX).trans (sup_le hFX (sup_le hW (sup_le (L .C (by decide)) (sup_le (R .Y (by decide)) (sup_le (R .K (by decide)) (L .EPX (by decide)))))))
  have hTPX : v c .TPX ≤ D := (c.net.rule .TPX).trans (sup_le hZPX (R .PX (by decide)))
  have hZPY : v c .ZPY ≤ D := (c.net.rule .ZPY).trans (sup_le hFY (sup_le hW (sup_le (L .C (by decide)) (sup_le (L .X (by decide)) (sup_le (R .K (by decide)) (R .EPY (by decide)))))))
  have hIPY : v c .IPY ≤ D := (c.net.rule .IPY).trans (sup_le hZPY (R .EPY (by decide)))
  have hZQB : v c .ZQB ≤ D := (c.net.rule .ZQB).trans (sup_le hFK (sup_le (L .QC (by decide)) (sup_le hW (sup_le hB (sup_le hU (R .EQB (by decide)))))))
  have hIQB : v c .IQB ≤ D := (c.net.rule .IQB).trans (sup_le hZQB (R .EQB (by decide)))
  have hV : v c .V ≤ D := (c.net.rule .V).trans (sup_le (L .X (by decide)) (R .Y (by decide)))
  have hZQC : v c .ZQC ≤ D := (c.net.rule .ZQC).trans (sup_le hFK (sup_le (L .QB (by decide)) (sup_le hW (sup_le (L .C (by decide)) (sup_le hV (R .EQC (by decide)))))))
  have hIQC : v c .IQC ≤ D := (c.net.rule .IQC).trans (sup_le hZQC (R .EQC (by decide)))
  have hTC : v c .TC ≤ D := (c.net.rule .TC).trans (sup_le hZC (L .C (by decide)))
  have hTX : v c .TX ≤ D := (c.net.rule .TX).trans (sup_le hZX (L .X (by decide)))
  have hIY : v c .IY ≤ D := (c.net.rule .IY).trans (sup_le hZY (L .EY (by decide)))
  have hIK : v c .IK ≤ D := (c.net.rule .IK).trans (sup_le hZK (L .EK (by decide)))
  have hIPC : v c .IPC ≤ D := (c.net.rule .IPC).trans (sup_le hZPC (L .EPC (by decide)))
  have hIPX : v c .IPX ≤ D := (c.net.rule .IPX).trans (sup_le hZPX (L .EPX (by decide)))
  have hTPY : v c .TPY ≤ D := (c.net.rule .TPY).trans (sup_le hZPY (L .PY (by decide)))
  have hTQB : v c .TQB ≤ D := (c.net.rule .TQB).trans (sup_le hZQB (L .QB (by decide)))
  have hTQC : v c .TQC ≤ D := (c.net.rule .TQC).trans (sup_le hZQC (L .QC (by decide)))
  exact sup_le ((decL c h).trans (sup_le hIC (sup_le hIX (sup_le hTY (sup_le hTK (sup_le hTPC (sup_le hTPX (sup_le hIPY (sup_le hIQB hIQC)))))))))
    ((decR c h).trans (sup_le hTC (sup_le hTX (sup_le hIY (sup_le hIK (sup_le hIPC (sup_le hIPX (sup_le hTPY (sup_le hTQB hTQC)))))))))

lemma identifyL : l c ≤ pack (v c) portL := by
  apply dep.mpr
  intro a b e
  let m : c.L × c.R := (b.1,a.2)
  have u := dep.mp (leftPorts c) (show same (l c) b m from rfl)
  have z := dep.mp (rightPorts c) (show same (r c) a m from rfl)
  exact (joinSame.mp (dep.mp (together c h) (joinSame.mpr ⟨sameTr e u, z⟩))).1

lemma identifyR : r c ≤ pack (v c) portR := by
  apply dep.mpr
  intro a b e
  let m : c.L × c.R := (a.1,b.2)
  have u := dep.mp (rightPorts c) (show same (r c) b m from rfl)
  have z := dep.mp (leftPorts c) (show same (l c) a m from rfl)
  exact (joinSame.mp (dep.mp (together c h) (joinSame.mpr ⟨z, sameTr e u⟩))).2

lemma portTotal : 336*n - delta c ≤ (μ c).H (extras c ⊔ core c) := by
  rw [← full]
  apply (μ c).mono
  apply (together c h).trans
  have e (w) (hw : w ∈ [.EC, .EX, .EY, .EK, .PC, .EPC, .PX, .EPX, .PY, .EPY, .QB, .EQB, .QC, .EQC]) : v c w ≤ extras c ⊔ core c :=
    (pack_le.mp (le_refl (extras c)) w hw).trans le_sup_left
  have d (w) (hw : w ∈ [.C,.X,.Y,.K]) : v c w ≤ extras c ⊔ core c :=
    (pack_le.mp (le_refl (core c)) w hw).trans le_sup_right
  exact sup_le (sup_le (d .C (by decide)) (sup_le (d .X (by decide)) (sup_le (e .EY (by decide)) (sup_le (e .EK (by decide)) (sup_le (e .EPC (by decide)) (sup_le (e .EPX (by decide)) (sup_le (e .PY (by decide)) (sup_le (e .QB (by decide)) (e .QC (by decide))))))))))
    (sup_le (e .EC (by decide)) (sup_le (e .EX (by decide)) (sup_le (d .Y (by decide)) (sup_le (d .K (by decide)) (sup_le (e .PC (by decide)) (sup_le (e .PX (by decide)) (sup_le (e .EPY (by decide)) (sup_le (e .EQB (by decide)) (e .EQC (by decide))))))))))

omit h in
lemma extrasSize : (μ c).H (extras c) ≤ 264*n := by
  simpa only [Nat.cast_ofNat] using bits c [.EC, .EX, .EY, .EK, .PC, .EPC, .PX, .EPX, .PY, .EPY, .QB, .EQB, .QC, .EQC] 264 (by decide)

lemma extraCost : 264*n - delta c ≤ (μ c).cost (extras c) (core c) := by
  have d : (μ c).H (pack (v c) [.C, .X, .Y, .K]) ≤ 72 * (n : ℝ) := by
    simpa only [Nat.cast_ofNat] using bits c [.C, .X, .Y, .K] 72 (by decide)
  unfold cost
  linarith only [d,portTotal c h]

lemma coreSize : 72*n - delta c ≤ (μ c).H (core c) := by
  linarith only [portTotal c h,extrasSize c,(μ c).split (le_refl (extras c ⊔ core c))]

omit h in
lemma abDep : v c .A ⊔ v c .B ≤ (v c .C ⊔ v c .X) ⊔ v c .Y :=
  sup_le ((aLocal c).trans le_sup_left)
    ((c.net.rule .B).trans (sup_le (le_sup_of_le_left le_sup_left) le_sup_right))

lemma cutL : Cut (l c) (r c) (pack (v c) [.C, .X]) (pack (v c) [.Y])
    (v c .A ⊔ v c .B) (288*n) := by
  let U := pack (v c) [.TY, .TK, .TPC, .TPX, .IPY, .IQB, .IQC]
  let V := pack (v c) [.EC, .EX, .K, .PC, .PX, .EPY, .EQB, .EQC]
  let D := U ⊔ (V ⊔ (v c .A ⊔ v c .B))
  have hFC : v c .FC ≤ D := (c.net.rule .FC).trans (sup_le (le_sup_of_le_right (le_sup_of_le_right le_sup_left)) (sup_le (le_sup_of_le_right (le_sup_of_le_right le_sup_right)) (le_sup_of_le_right (le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left)))))))
  have hZC : v c .ZC ≤ D := (c.net.rule .ZC).trans (sup_le hFC (sup_le (le_sup_of_le_right (le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left))))) (le_sup_of_le_right (le_sup_of_le_left le_sup_left))))
  have hIC : v c .IC ≤ D := (c.net.rule .IC).trans (sup_le hZC (le_sup_of_le_right (le_sup_of_le_left le_sup_left)))
  have hFX : v c .FX ≤ D := (c.net.rule .FX).trans (sup_le (le_sup_of_le_right (le_sup_of_le_right le_sup_left)) (sup_le (le_sup_of_le_right (le_sup_of_le_right le_sup_right)) (le_sup_of_le_right (le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left))))))))
  have hZX : v c .ZX ≤ D := (c.net.rule .ZX).trans (sup_le hFX (sup_le (le_sup_of_le_right (le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left)))))) (le_sup_of_le_right (le_sup_of_le_left (le_sup_of_le_right le_sup_left)))))
  have hIX : v c .IX ≤ D := (c.net.rule .IX).trans (sup_le hZX (le_sup_of_le_right (le_sup_of_le_left (le_sup_of_le_right le_sup_left))))
  have hs : l c ≤ D := (decL c h).trans (sup_le hIC (sup_le hIX (sup_le (le_sup_of_le_left le_sup_left) (sup_le (le_sup_of_le_left (le_sup_of_le_right le_sup_left)) (sup_le (le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_right le_sup_left))) (sup_le (le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left)))) (sup_le (le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left))))) (sup_le (le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left)))))) (le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_right))))))))))))))
  have ht : r c ≤ V ⊔ (pack (v c) [.Y]) :=
    (identifyR c h).trans (sup_le (le_sup_of_le_left le_sup_left) (sup_le (le_sup_of_le_left (le_sup_of_le_right le_sup_left)) (sup_le (le_sup_of_le_right le_rfl) (sup_le (le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_right le_sup_left))) (sup_le (le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left)))) (sup_le (le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left))))) (sup_le (le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left)))))) (sup_le (le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left))))))) (le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_right)))))))))))))))
  apply cutOfRemainder (U := U) (V := V)
    (sup_le (c.net.rule .C) (c.net.rule .X))
    (abDep c) ht hs
  intro Λ inst Q f
  have b1 := listBits c Q f [.TY, .TK, .TPC, .TPX, .IPY, .IQB, .IQC]
  have b2 := listBits c Q f [.EC, .EX, .K, .PC, .PX, .EPY, .EQB, .EQC]
  rw [show ([.TY, .TK, .TPC, .TPX, .IPY, .IQB, .IQC].map width).sum = 132 by decide, Nat.cast_ofNat] at b1
  rw [show ([.EC, .EX, .K, .PC, .PX, .EPY, .EQB, .EQC].map width).sum = 156 by decide, Nat.cast_ofNat] at b2
  linarith only [b1,b2]

lemma cutR : Cut (r c) (l c) (pack (v c) [.Y]) (pack (v c) [.C, .X])
    (v c .A ⊔ v c .B) (288*n) := by
  let U := pack (v c) [.TC, .TX, .IK, .IPC, .IPX, .TPY, .TQB, .TQC]
  let V := pack (v c) [.EY, .EK, .EPC, .EPX, .PY, .QB, .QC]
  let D := U ⊔ (V ⊔ (v c .A ⊔ v c .B))
  have hFY : v c .FY ≤ D := (c.net.rule .FY).trans (sup_le (le_sup_of_le_right (le_sup_of_le_right le_sup_left)) (sup_le (le_sup_of_le_right (le_sup_of_le_right le_sup_right)) (le_sup_of_le_right (le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left))))))))
  have hZY : v c .ZY ≤ D := (c.net.rule .ZY).trans (sup_le hFY (sup_le (le_sup_of_le_right (le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left)))))) (le_sup_of_le_right (le_sup_of_le_left le_sup_left))))
  have hIY : v c .IY ≤ D := (c.net.rule .IY).trans (sup_le hZY (le_sup_of_le_right (le_sup_of_le_left le_sup_left)))
  have hs : r c ≤ D := (decR c h).trans (sup_le (le_sup_of_le_left le_sup_left) (sup_le (le_sup_of_le_left (le_sup_of_le_right le_sup_left)) (sup_le hIY (sup_le (le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_right le_sup_left))) (sup_le (le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left)))) (sup_le (le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left))))) (sup_le (le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left)))))) (sup_le (le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left))))))) (le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_right)))))))))))))))
  have ht : l c ≤ V ⊔ (pack (v c) [.C, .X]) :=
    (identifyL c h).trans (sup_le (le_sup_of_le_right le_sup_left) (sup_le (le_sup_of_le_right le_sup_right) (sup_le (le_sup_of_le_left le_sup_left) (sup_le (le_sup_of_le_left (le_sup_of_le_right le_sup_left)) (sup_le (le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_right le_sup_left))) (sup_le (le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left)))) (sup_le (le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left))))) (sup_le (le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left)))))) (le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_right))))))))))))))
  apply cutOfRemainder (U := U) (V := V)
    (c.net.rule .Y)
    ((abDep c).trans (sup_comm _ _).le) ht hs
  intro Λ inst Q f
  have b1 := listBits c Q f [.TC, .TX, .IK, .IPC, .IPX, .TPY, .TQB, .TQC]
  have b2 := listBits c Q f [.EY, .EK, .EPC, .EPX, .PY, .QB, .QC]
  rw [show ([.TC, .TX, .IK, .IPC, .IPX, .TPY, .TQB, .TQC].map width).sum = 156 by decide, Nat.cast_ofNat] at b1
  rw [show ([.EY, .EK, .EPC, .EPX, .PY, .QB, .QC].map width).sum = 132 by decide, Nat.cast_ofNat] at b2
  linarith only [b1,b2]

end TwoUnicast.Net
