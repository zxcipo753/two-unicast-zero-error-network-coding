module

public import TwoUnicast.Ports

@[expose] public section
noncomputable section
namespace TwoUnicast.Net
open SpecDefs Law
variable {n : ℕ} (c : Block 0 n) (h : exactCode c)

include h in
lemma receiveL (w : Wire) (_hw : w ∈ sinkL) (Z : Var (c.L × c.R)) (hz : v c w ≤ Z)
    (k : ℕ) (e : ((sinkL.erase w).map width).sum + k = 168) :
    (μ c).cost (l c) Z ≤ 168*n - (k : ℝ)*n := by
  have rem : l c ≤ pack (v c) (sinkL.erase w) ⊔ Z := by
    apply (decL c h).trans
    apply pack_le.mpr
    intro u hu
    by_cases eq : u = w
    · subst u
      exact hz.trans le_sup_right
    · have hm := (List.mem_erase_of_ne eq).mpr hu
      exact (pack_le.mp (le_refl (pack (v c) (sinkL.erase w))) u hm).trans le_sup_left
  apply ((μ c).bound rem).trans
  apply (bits c (sinkL.erase w) _ rfl).trans
  have t : (((sinkL.erase w).map width).sum : ℝ) + k = 168 := by exact_mod_cast e
  rw [show (((sinkL.erase w).map width).sum : ℝ) = 168 - k by linarith, sub_mul]

include h in
lemma receiveR (w : Wire) (_hw : w ∈ sinkR) (Z : Var (c.L × c.R)) (hz : v c w ≤ Z)
    (k : ℕ) (e : ((sinkR.erase w).map width).sum + k = 168) :
    (μ c).cost (r c) Z ≤ 168*n - (k : ℝ)*n := by
  have rem : r c ≤ pack (v c) (sinkR.erase w) ⊔ Z := by
    apply (decR c h).trans
    apply pack_le.mpr
    intro u hu
    by_cases eq : u = w
    · subst u
      exact hz.trans le_sup_right
    · have hm := (List.mem_erase_of_ne eq).mpr hu
      exact (pack_le.mp (le_refl (pack (v c) (sinkR.erase w))) u hm).trans le_sup_left
  apply ((μ c).bound rem).trans
  apply (bits c (sinkR.erase w) _ rfl).trans
  have t : (((sinkR.erase w).map width).sum : ℝ) + k = 168 := by exact_mod_cast e
  rw [show (((sinkR.erase w).map width).sum : ℝ) = 168 - k by linarith, sub_mul]

include h

lemma rowC : (μ c).cost (v c .C) (pack (v c) [.FC, .PC, .EC]) ≤ delta c := by
  have a := receiveL c h .IC (by decide) (v c .ZC ⊔ v c .EC) (c.net.rule .IC) 24 (by decide)
  have b := receiveR c h .TC (by decide) (v c .ZC ⊔ v c .C) (c.net.rule .TC) 24 (by decide)
  rw [Nat.cast_ofNat] at a b
  have e : v c .ZC ⊔ v c .EC ≤ pack (v c) [.FC, .PC, .EC] :=
    sup_le (c.net.rule .ZC) (le_sup_of_le_right le_sup_right)
  apply (μ c).simultaneous (S := l c) (T := r c) (I := v c .C) (E := v c .EC) (c.net.rule .C) (c.net.rule .EC) e a b
  · simpa only [pack, Nat.cast_ofNat] using bits c [.C] 24 (by decide)
  · simpa only [pack, Nat.cast_ofNat] using bits c [.ZC] 24 (by decide)
  · rw [full]
    linarith

lemma rowX : (μ c).cost (v c .X) (pack (v c) [.FX, .PX, .EX]) ≤ delta c := by
  have a := receiveL c h .IX (by decide) (v c .ZX ⊔ v c .EX) (c.net.rule .IX) 12 (by decide)
  have b := receiveR c h .TX (by decide) (v c .ZX ⊔ v c .X) (c.net.rule .TX) 12 (by decide)
  rw [Nat.cast_ofNat] at a b
  have e : v c .ZX ⊔ v c .EX ≤ pack (v c) [.FX, .PX, .EX] :=
    sup_le (c.net.rule .ZX) (le_sup_of_le_right le_sup_right)
  apply (μ c).simultaneous (S := l c) (T := r c) (I := v c .X) (E := v c .EX) (c.net.rule .X) (c.net.rule .EX) e a b
  · simpa only [pack, Nat.cast_ofNat] using bits c [.X] 12 (by decide)
  · simpa only [pack, Nat.cast_ofNat] using bits c [.ZX] 12 (by decide)
  · rw [full]
    linarith

lemma rowY : (μ c).cost (v c .Y) (pack (v c) [.FY, .PY, .EY]) ≤ delta c := by
  have a := receiveR c h .IY (by decide) (v c .ZY ⊔ v c .EY) (c.net.rule .IY) 12 (by decide)
  have b := receiveL c h .TY (by decide) (v c .ZY ⊔ v c .Y) (c.net.rule .TY) 12 (by decide)
  rw [Nat.cast_ofNat] at a b
  have e : v c .ZY ⊔ v c .EY ≤ pack (v c) [.FY, .PY, .EY] :=
    sup_le (c.net.rule .ZY) (le_sup_of_le_right le_sup_right)
  apply (μ c).simultaneous (S := r c) (T := l c) (I := v c .Y) (E := v c .EY) (c.net.rule .Y) (c.net.rule .EY) e a b
  · simpa only [pack, Nat.cast_ofNat] using bits c [.Y] 12 (by decide)
  · simpa only [pack, Nat.cast_ofNat] using bits c [.ZY] 12 (by decide)
  · rw [sup_comm (r c) (l c), full]
    linarith

lemma rowK : (μ c).cost (v c .K) (pack (v c) [.FK, .QB, .QC, .EK]) ≤ delta c := by
  have a := receiveR c h .IK (by decide) (v c .ZK ⊔ v c .EK) (c.net.rule .IK) 24 (by decide)
  have b := receiveL c h .TK (by decide) (v c .ZK ⊔ v c .K) (c.net.rule .TK) 24 (by decide)
  rw [Nat.cast_ofNat] at a b
  have e : v c .ZK ⊔ v c .EK ≤ pack (v c) [.FK, .QB, .QC, .EK] :=
    sup_le (c.net.rule .ZK) (le_sup_of_le_right (le_sup_of_le_right le_sup_right))
  apply (μ c).simultaneous (S := r c) (T := l c) (I := v c .K) (E := v c .EK) (c.net.rule .K) (c.net.rule .EK) e a b
  · simpa only [pack, Nat.cast_ofNat] using bits c [.K] 24 (by decide)
  · simpa only [pack, Nat.cast_ofNat] using bits c [.ZK] 24 (by decide)
  · rw [sup_comm (r c) (l c), full]
    linarith

lemma rowPC : (μ c).cost (v c .PC) (pack (v c) [.FC, .W, .X, .Y, .K, .EPC]) ≤ delta c := by
  have a := receiveR c h .IPC (by decide) (v c .ZPC ⊔ v c .EPC) (c.net.rule .IPC) 24 (by decide)
  have b := receiveL c h .TPC (by decide) (v c .ZPC ⊔ v c .PC) (c.net.rule .TPC) 24 (by decide)
  rw [Nat.cast_ofNat] at a b
  have e : v c .ZPC ⊔ v c .EPC ≤ pack (v c) [.FC, .W, .X, .Y, .K, .EPC] :=
    sup_le (c.net.rule .ZPC) (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_right))))
  apply (μ c).simultaneous (S := r c) (T := l c) (I := v c .PC) (E := v c .EPC) (c.net.rule .PC) (c.net.rule .EPC) e a b
  · simpa only [pack, Nat.cast_ofNat] using bits c [.PC] 24 (by decide)
  · simpa only [pack, Nat.cast_ofNat] using bits c [.ZPC] 24 (by decide)
  · rw [sup_comm (r c) (l c), full]
    linarith

lemma rowPX : (μ c).cost (v c .PX) (pack (v c) [.FX, .W, .C, .Y, .K, .EPX]) ≤ delta c := by
  have a := receiveR c h .IPX (by decide) (v c .ZPX ⊔ v c .EPX) (c.net.rule .IPX) 12 (by decide)
  have b := receiveL c h .TPX (by decide) (v c .ZPX ⊔ v c .PX) (c.net.rule .TPX) 12 (by decide)
  rw [Nat.cast_ofNat] at a b
  have e : v c .ZPX ⊔ v c .EPX ≤ pack (v c) [.FX, .W, .C, .Y, .K, .EPX] :=
    sup_le (c.net.rule .ZPX) (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_right))))
  apply (μ c).simultaneous (S := r c) (T := l c) (I := v c .PX) (E := v c .EPX) (c.net.rule .PX) (c.net.rule .EPX) e a b
  · simpa only [pack, Nat.cast_ofNat] using bits c [.PX] 12 (by decide)
  · simpa only [pack, Nat.cast_ofNat] using bits c [.ZPX] 12 (by decide)
  · rw [sup_comm (r c) (l c), full]
    linarith

lemma rowPY : (μ c).cost (v c .PY) (pack (v c) [.FY, .W, .C, .X, .K, .EPY]) ≤ delta c := by
  have a := receiveL c h .IPY (by decide) (v c .ZPY ⊔ v c .EPY) (c.net.rule .IPY) 12 (by decide)
  have b := receiveR c h .TPY (by decide) (v c .ZPY ⊔ v c .PY) (c.net.rule .TPY) 12 (by decide)
  rw [Nat.cast_ofNat] at a b
  have e : v c .ZPY ⊔ v c .EPY ≤ pack (v c) [.FY, .W, .C, .X, .K, .EPY] :=
    sup_le (c.net.rule .ZPY) (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_right))))
  apply (μ c).simultaneous (S := l c) (T := r c) (I := v c .PY) (E := v c .EPY) (c.net.rule .PY) (c.net.rule .EPY) e a b
  · simpa only [pack, Nat.cast_ofNat] using bits c [.PY] 12 (by decide)
  · simpa only [pack, Nat.cast_ofNat] using bits c [.ZPY] 12 (by decide)
  · rw [full]
    linarith

lemma rowQB : (μ c).cost (v c .QB) (pack (v c) [.FK, .QC, .W, .B, .U, .EQB]) ≤ delta c := by
  have a := receiveL c h .IQB (by decide) (v c .ZQB ⊔ v c .EQB) (c.net.rule .IQB) 24 (by decide)
  have b := receiveR c h .TQB (by decide) (v c .ZQB ⊔ v c .QB) (c.net.rule .TQB) 24 (by decide)
  rw [Nat.cast_ofNat] at a b
  have e : v c .ZQB ⊔ v c .EQB ≤ pack (v c) [.FK, .QC, .W, .B, .U, .EQB] :=
    sup_le (c.net.rule .ZQB) (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_right))))
  apply (μ c).simultaneous (S := l c) (T := r c) (I := v c .QB) (E := v c .EQB) (c.net.rule .QB) (c.net.rule .EQB) e a b
  · simpa only [pack, Nat.cast_ofNat] using bits c [.QB] 24 (by decide)
  · simpa only [pack, Nat.cast_ofNat] using bits c [.ZQB] 24 (by decide)
  · rw [full]
    linarith

lemma rowQC : (μ c).cost (v c .QC) (pack (v c) [.FK, .QB, .W, .C, .V, .EQC]) ≤ delta c := by
  have a := receiveL c h .IQC (by decide) (v c .ZQC ⊔ v c .EQC) (c.net.rule .IQC) 24 (by decide)
  have b := receiveR c h .TQC (by decide) (v c .ZQC ⊔ v c .QC) (c.net.rule .TQC) 24 (by decide)
  rw [Nat.cast_ofNat] at a b
  have e : v c .ZQC ⊔ v c .EQC ≤ pack (v c) [.FK, .QB, .W, .C, .V, .EQC] :=
    sup_le (c.net.rule .ZQC) (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_right))))
  apply (μ c).simultaneous (S := l c) (T := r c) (I := v c .QC) (E := v c .EQC) (c.net.rule .QC) (c.net.rule .EQC) e a b
  · simpa only [pack, Nat.cast_ofNat] using bits c [.QC] 24 (by decide)
  · simpa only [pack, Nat.cast_ofNat] using bits c [.ZQC] 24 (by decide)
  · rw [full]
    linarith

omit h in
lemma internalCore :
    v c .A ≤ core c ∧ v c .B ≤ core c ∧ v c .U ≤ core c ∧
    v c .V ≤ core c ∧ v c .W ≤ core c := by
  exact ⟨(aLocal c).trans (sup_le le_sup_left (le_sup_of_le_right le_sup_left)),
    (c.net.rule .B).trans (sup_le le_sup_left (le_sup_of_le_right (le_sup_of_le_right le_sup_left))),
    (c.net.rule .U).trans (sup_le le_sup_left (sup_le (le_sup_of_le_right le_sup_left) (le_sup_of_le_right (le_sup_of_le_right le_sup_left)))),
    (c.net.rule .V).trans (sup_le (le_sup_of_le_right le_sup_left) (le_sup_of_le_right (le_sup_of_le_right le_sup_left))),
    (c.net.rule .W).trans (sup_le le_sup_left (sup_le (le_sup_of_le_right le_sup_left) (sup_le (le_sup_of_le_right (le_sup_of_le_right le_sup_left)) (le_sup_of_le_right (le_sup_of_le_right le_sup_right)))))⟩

lemma dC : (μ c).cost (v c .C) (pack (v c) [.W, .X, .Y, .K]) ≤ 3*delta c := by
  obtain ⟨_,_, _, _, hW⟩ := internalCore c
  let D := pack (v c) [.EC, .EX, .EY, .EK, .EPC, .PX, .EPX, .PY, .EPY, .QB, .EQB, .QC, .EQC]
  have miss : extras c ≤ v c .PC ⊔ D :=
    (sup_le (le_sup_of_le_right le_sup_left) (sup_le (le_sup_of_le_right (le_sup_of_le_right le_sup_left)) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left))) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left)))) (sup_le le_sup_left (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left))))) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left)))))) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left))))))) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left)))))))) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left))))))))) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left)))))))))) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left))))))))))) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left)))))))))))) (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_right)))))))))))))))))))))))))
  have aux : (μ c).cost (v c .PC) (v c .FC ⊔ (D ⊔ pack (v c) [.W, .X, .Y, .K])) ≤ delta c :=
    ((μ c).less le_sup_left (Y := pack (v c) [.FC, .W, .X, .Y, .K, .EPC])
      (sup_le le_sup_left (sup_le (le_sup_of_le_right (le_sup_of_le_right le_sup_left)) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left))) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left)))) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_right)))) (le_sup_of_le_right (le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left)))))))))))).trans (rowPC c h)
  have lab : (μ c).cost (v c .C) (v c .PC ⊔ (v c .FC ⊔ (D ⊔ pack (v c) [.W, .X, .Y, .K]))) ≤ delta c :=
    ((μ c).less le_sup_left (Y := pack (v c) [.FC, .PC, .EC])
      (sup_le (le_sup_of_le_right le_sup_left) (sup_le le_sup_left (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_left le_sup_left)))))).trans (rowC c h)
  have hb : v c .C ⊔ (pack (v c) [.W, .X, .Y, .K]) ≤ core c := (sup_le le_sup_left (sup_le hW (sup_le (le_sup_of_le_right le_sup_left) (sup_le (le_sup_of_le_right (le_sup_of_le_right le_sup_left)) (le_sup_of_le_right (le_sup_of_le_right le_sup_right))))))
  have bd : (μ c).H (pack (v c) [.EC, .EX, .EY, .EK, .EPC, .PX, .EPX, .PY, .EPY, .QB, .EQB, .QC, .EQC]) ≤ 240 * (n : ℝ) := by
    simpa only [Nat.cast_ofNat] using bits c [.EC, .EX, .EY, .EK, .EPC, .PX, .EPX, .PY, .EPY, .QB, .EQB, .QC, .EQC] 240 (by decide)
  have bf : (μ c).H (pack (v c) [.FC]) ≤ 24 * (n : ℝ) := by
    simpa only [Nat.cast_ofNat] using bits c [.FC] 24 (by decide)
  apply (μ c).secondary (c := 24*n) hb miss _ bf (extraCost c h) aux lab
  linarith only [bd]

lemma dX : (μ c).cost (v c .X) (pack (v c) [.W, .C, .Y, .K]) ≤ 3*delta c := by
  obtain ⟨_,_, _, _, hW⟩ := internalCore c
  let D := pack (v c) [.EC, .EX, .EY, .EK, .PC, .EPC, .EPX, .PY, .EPY, .QB, .EQB, .QC, .EQC]
  have miss : extras c ≤ v c .PX ⊔ D :=
    (sup_le (le_sup_of_le_right le_sup_left) (sup_le (le_sup_of_le_right (le_sup_of_le_right le_sup_left)) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left))) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left)))) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left))))) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left)))))) (sup_le le_sup_left (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left))))))) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left)))))))) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left))))))))) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left)))))))))) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left))))))))))) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left)))))))))))) (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_right)))))))))))))))))))))))))
  have aux : (μ c).cost (v c .PX) (v c .FX ⊔ (D ⊔ pack (v c) [.W, .C, .Y, .K])) ≤ delta c :=
    ((μ c).less le_sup_left (Y := pack (v c) [.FX, .W, .C, .Y, .K, .EPX])
      (sup_le le_sup_left (sup_le (le_sup_of_le_right (le_sup_of_le_right le_sup_left)) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left))) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left)))) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_right)))) (le_sup_of_le_right (le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left)))))))))))))).trans (rowPX c h)
  have lab : (μ c).cost (v c .X) (v c .PX ⊔ (v c .FX ⊔ (D ⊔ pack (v c) [.W, .C, .Y, .K]))) ≤ delta c :=
    ((μ c).less le_sup_left (Y := pack (v c) [.FX, .PX, .EX])
      (sup_le (le_sup_of_le_right le_sup_left) (sup_le le_sup_left (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_left (le_sup_of_le_right le_sup_left))))))).trans (rowX c h)
  have hb : v c .X ⊔ (pack (v c) [.W, .C, .Y, .K]) ≤ core c := (sup_le (le_sup_of_le_right le_sup_left) (sup_le hW (sup_le le_sup_left (sup_le (le_sup_of_le_right (le_sup_of_le_right le_sup_left)) (le_sup_of_le_right (le_sup_of_le_right le_sup_right))))))
  have bd : (μ c).H (pack (v c) [.EC, .EX, .EY, .EK, .PC, .EPC, .EPX, .PY, .EPY, .QB, .EQB, .QC, .EQC]) ≤ 252 * (n : ℝ) := by
    simpa only [Nat.cast_ofNat] using bits c [.EC, .EX, .EY, .EK, .PC, .EPC, .EPX, .PY, .EPY, .QB, .EQB, .QC, .EQC] 252 (by decide)
  have bf : (μ c).H (pack (v c) [.FX]) ≤ 12 * (n : ℝ) := by
    simpa only [Nat.cast_ofNat] using bits c [.FX] 12 (by decide)
  apply (μ c).secondary (c := 12*n) hb miss _ bf (extraCost c h) aux lab
  linarith only [bd]

lemma dY : (μ c).cost (v c .Y) (pack (v c) [.W, .C, .X, .K]) ≤ 3*delta c := by
  obtain ⟨_,_, _, _, hW⟩ := internalCore c
  let D := pack (v c) [.EC, .EX, .EY, .EK, .PC, .EPC, .PX, .EPX, .EPY, .QB, .EQB, .QC, .EQC]
  have miss : extras c ≤ v c .PY ⊔ D :=
    (sup_le (le_sup_of_le_right le_sup_left) (sup_le (le_sup_of_le_right (le_sup_of_le_right le_sup_left)) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left))) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left)))) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left))))) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left)))))) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left))))))) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left)))))))) (sup_le le_sup_left (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left))))))))) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left)))))))))) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left))))))))))) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left)))))))))))) (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_right)))))))))))))))))))))))))
  have aux : (μ c).cost (v c .PY) (v c .FY ⊔ (D ⊔ pack (v c) [.W, .C, .X, .K])) ≤ delta c :=
    ((μ c).less le_sup_left (Y := pack (v c) [.FY, .W, .C, .X, .K, .EPY])
      (sup_le le_sup_left (sup_le (le_sup_of_le_right (le_sup_of_le_right le_sup_left)) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left))) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left)))) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_right)))) (le_sup_of_le_right (le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left)))))))))))))))).trans (rowPY c h)
  have lab : (μ c).cost (v c .Y) (v c .PY ⊔ (v c .FY ⊔ (D ⊔ pack (v c) [.W, .C, .X, .K]))) ≤ delta c :=
    ((μ c).less le_sup_left (Y := pack (v c) [.FY, .PY, .EY])
      (sup_le (le_sup_of_le_right le_sup_left) (sup_le le_sup_left (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_right le_sup_left)))))))).trans (rowY c h)
  have hb : v c .Y ⊔ (pack (v c) [.W, .C, .X, .K]) ≤ core c := (sup_le (le_sup_of_le_right (le_sup_of_le_right le_sup_left)) (sup_le hW (sup_le le_sup_left (sup_le (le_sup_of_le_right le_sup_left) (le_sup_of_le_right (le_sup_of_le_right le_sup_right))))))
  have bd : (μ c).H (pack (v c) [.EC, .EX, .EY, .EK, .PC, .EPC, .PX, .EPX, .EPY, .QB, .EQB, .QC, .EQC]) ≤ 252 * (n : ℝ) := by
    simpa only [Nat.cast_ofNat] using bits c [.EC, .EX, .EY, .EK, .PC, .EPC, .PX, .EPX, .EPY, .QB, .EQB, .QC, .EQC] 252 (by decide)
  have bf : (μ c).H (pack (v c) [.FY]) ≤ 12 * (n : ℝ) := by
    simpa only [Nat.cast_ofNat] using bits c [.FY] 12 (by decide)
  apply (μ c).secondary (c := 12*n) hb miss _ bf (extraCost c h) aux lab
  linarith only [bd]

lemma kB : (μ c).cost (v c .K) (pack (v c) [.W, .B, .U]) ≤ 3*delta c := by
  obtain ⟨_,hB, hU, _, hW⟩ := internalCore c
  let D := pack (v c) [.EC, .EX, .EY, .EK, .PC, .EPC, .PX, .EPX, .PY, .EPY, .EQB, .QC, .EQC]
  have miss : extras c ≤ v c .QB ⊔ D :=
    (sup_le (le_sup_of_le_right le_sup_left) (sup_le (le_sup_of_le_right (le_sup_of_le_right le_sup_left)) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left))) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left)))) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left))))) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left)))))) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left))))))) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left)))))))) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left))))))))) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left)))))))))) (sup_le le_sup_left (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left))))))))))) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left)))))))))))) (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_right)))))))))))))))))))))))))
  have aux : (μ c).cost (v c .QB) (v c .FK ⊔ (D ⊔ pack (v c) [.W, .B, .U])) ≤ delta c :=
    ((μ c).less le_sup_left (Y := pack (v c) [.FK, .QC, .W, .B, .U, .EQB])
      (sup_le le_sup_left (sup_le (le_sup_of_le_right (le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left))))))))))))) (sup_le (le_sup_of_le_right (le_sup_of_le_right le_sup_left)) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left))) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_right))) (le_sup_of_le_right (le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left)))))))))))))))))).trans (rowQB c h)
  have lab : (μ c).cost (v c .K) (v c .QB ⊔ (v c .FK ⊔ (D ⊔ pack (v c) [.W, .B, .U]))) ≤ delta c :=
    ((μ c).less le_sup_left (Y := pack (v c) [.FK, .QB, .QC, .EK])
      (sup_le (le_sup_of_le_right le_sup_left) (sup_le le_sup_left (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left)))))))))))))) (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left)))))))))).trans (rowK c h)
  have hb : v c .K ⊔ (pack (v c) [.W, .B, .U]) ≤ core c := (sup_le (le_sup_of_le_right (le_sup_of_le_right le_sup_right)) (sup_le hW (sup_le hB hU)))
  have bd : (μ c).H (pack (v c) [.EC, .EX, .EY, .EK, .PC, .EPC, .PX, .EPX, .PY, .EPY, .EQB, .QC, .EQC]) ≤ 240 * (n : ℝ) := by
    simpa only [Nat.cast_ofNat] using bits c [.EC, .EX, .EY, .EK, .PC, .EPC, .PX, .EPX, .PY, .EPY, .EQB, .QC, .EQC] 240 (by decide)
  have bf : (μ c).H (pack (v c) [.FK]) ≤ 24 * (n : ℝ) := by
    simpa only [Nat.cast_ofNat] using bits c [.FK] 24 (by decide)
  apply (μ c).secondary (c := 24*n) hb miss _ bf (extraCost c h) aux lab
  linarith only [bd]

lemma kC : (μ c).cost (v c .K) (pack (v c) [.W, .C, .V]) ≤ 3*delta c := by
  obtain ⟨_,_, _, hV, hW⟩ := internalCore c
  let D := pack (v c) [.EC, .EX, .EY, .EK, .PC, .EPC, .PX, .EPX, .PY, .EPY, .QB, .EQB, .EQC]
  have miss : extras c ≤ v c .QC ⊔ D :=
    (sup_le (le_sup_of_le_right le_sup_left) (sup_le (le_sup_of_le_right (le_sup_of_le_right le_sup_left)) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left))) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left)))) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left))))) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left)))))) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left))))))) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left)))))))) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left))))))))) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left)))))))))) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left))))))))))) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left)))))))))))) (sup_le le_sup_left (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_right)))))))))))))))))))))))))
  have aux : (μ c).cost (v c .QC) (v c .FK ⊔ (D ⊔ pack (v c) [.W, .C, .V])) ≤ delta c :=
    ((μ c).less le_sup_left (Y := pack (v c) [.FK, .QB, .W, .C, .V, .EQC])
      (sup_le le_sup_left (sup_le (le_sup_of_le_right (le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left)))))))))))) (sup_le (le_sup_of_le_right (le_sup_of_le_right le_sup_left)) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left))) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_right))) (le_sup_of_le_right (le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_right))))))))))))))))))).trans (rowQC c h)
  have lab : (μ c).cost (v c .K) (v c .QC ⊔ (v c .FK ⊔ (D ⊔ pack (v c) [.W, .C, .V]))) ≤ delta c :=
    ((μ c).less le_sup_left (Y := pack (v c) [.FK, .QB, .QC, .EK])
      (sup_le (le_sup_of_le_right le_sup_left) (sup_le (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left))))))))))))) (sup_le le_sup_left (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_right le_sup_left)))))))))).trans (rowK c h)
  have hb : v c .K ⊔ (pack (v c) [.W, .C, .V]) ≤ core c := (sup_le (le_sup_of_le_right (le_sup_of_le_right le_sup_right)) (sup_le hW (sup_le le_sup_left hV)))
  have bd : (μ c).H (pack (v c) [.EC, .EX, .EY, .EK, .PC, .EPC, .PX, .EPX, .PY, .EPY, .QB, .EQB, .EQC]) ≤ 240 * (n : ℝ) := by
    simpa only [Nat.cast_ofNat] using bits c [.EC, .EX, .EY, .EK, .PC, .EPC, .PX, .EPX, .PY, .EPY, .QB, .EQB, .EQC] 240 (by decide)
  have bf : (μ c).H (pack (v c) [.FK]) ≤ 24 * (n : ℝ) := by
    simpa only [Nat.cast_ofNat] using bits c [.FK] 24 (by decide)
  apply (μ c).secondary (c := 24*n) hb miss _ bf (extraCost c h) aux lab
  linarith only [bd]

lemma kA : (μ c).cost (v c .K) (v c .W ⊔ (v c .A ⊔ v c .U)) ≤ 2*delta c := by
  obtain ⟨ha,_,hu,_,hw⟩ := internalCore c
  let D := extras c ⊔ (v c .W ⊔ (v c .A ⊔ v c .U))
  have ex (w) (e : w ∈ [.EC, .EX, .EY, .EK, .PC, .EPC, .PX, .EPX, .PY, .EPY, .QB, .EQB, .QC, .EQC]) : v c w ≤ D :=
    (pack_le.mp (le_refl (extras c)) w e).trans le_sup_left
  have f : v c .FK ≤ D := (c.net.rule .FK).trans
    (sup_le (le_sup_of_le_right le_sup_left)
      (sup_le (le_sup_of_le_right (le_sup_of_le_right le_sup_left))
        (sup_le (le_sup_of_le_right (le_sup_of_le_right le_sup_right))
          (sup_le (ex .QB (by decide)) (ex .QC (by decide))))))
  have lb : pack (v c) [.FK,.QB,.QC,.EK] ≤ D :=
    sup_le f (sup_le (ex .QB (by decide)) (sup_le (ex .QC (by decide)) (ex .EK (by decide))))
  have hk : v c .K ≤ core c := le_sup_of_le_right (le_sup_of_le_right le_sup_right)
  exact (μ c).directKey (sup_le hk (sup_le hw (sup_le ha hu))) (extrasSize c)
    (extraCost c h) (((μ c).less le_sup_left lb).trans (rowK c h))

theorem finiteGap : (n : ℝ)/26 ≤ delta c := by
  have m := (μ c).coreBound (V := v c .V) (pairSplice c.L c.R)
    (show v c .C ⊔ v c .X ≤ l c from sup_le (c.net.rule .C) (c.net.rule .X))
    (show v c .Y ≤ r c from c.net.rule .Y)
    (aLocal c) (show v c .B ≤ v c .C ⊔ v c .Y from c.net.rule .B)
    (cutL c h) (cutR c h) (full c).ge (coreSize c h)
    (by simpa only [pack, Nat.cast_ofNat] using bits c [.C] 24 (by decide))
    (by simpa only [pack, Nat.cast_ofNat] using bits c [.X] 12 (by decide))
    (by simpa only [pack, Nat.cast_ofNat] using bits c [.Y] 12 (by decide))
    (by simpa only [pack, Nat.cast_ofNat] using bits c [.A] 26 (by decide))
    (by simpa only [pack, Nat.cast_ofNat] using bits c [.B] 24 (by decide))
    (by simpa only [pack, Nat.cast_ofNat] using bits c [.U] 12 (by decide))
    (by simpa only [pack, Nat.cast_ofNat] using bits c [.V] 21 (by decide))
    (by simpa only [pack, Nat.cast_ofNat] using bits c [.W] 24 (by decide))
    (dC c h) (dX c h) (dY c h) (kA c h) (kB c h) (kC c h)
  linarith only [m, Nat.cast_nonneg (α := ℝ) n]

end TwoUnicast.Net
