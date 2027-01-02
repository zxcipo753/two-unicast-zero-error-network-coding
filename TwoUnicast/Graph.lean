module

public import TwoUnicast.Wiring

@[expose] public section
namespace TwoUnicast.Graph
open SpecDefs

set_option maxRecDepth 2000000 in
lemma countV : Fintype.card Vertex = 76 := by decide
set_option maxRecDepth 2000000 in
lemma countE : base.length = 160 := by decide
lemma countAug : (graph true).length = 161 := by simp [graph, countE]
set_option maxRecDepth 2000000 in
lemma total : (base.map Arc.bits).sum = 3064 := by decide
lemma ports : (portL.map width).sum = 168 ∧ (portR.map width).sum = 168 ∧
    (sinkL.map width).sum = 168 ∧ (sinkR.map width).sum = 168 := by decide

lemma rising (aug : Bool) (e : Arc) (he : e ∈ graph aug) :
    layer aug e.tail < layer aug e.head := by
  have h : ∀ w : Wire, w ≠ .J → ∀ d ∈ mainArc w :: fan w, layer aug d.tail < layer aug d.head := by
    intro w
    cases w <;> cases aug <;> decide
  have base_step (b : e ∈ base) : layer aug e.tail < layer aug e.head := by
    obtain ⟨w,hw,hd⟩ := List.mem_flatMap.mp b
    exact h w (fun eq => (by decide : Wire.J ∉ oldWires) (eq ▸ hw)) _ hd
  cases aug with
  | false => exact base_step he
  | true =>
    rcases List.mem_cons.mp he with rfl | hm
    · decide
    · exact base_step hm

lemma lengthBound {aug : Bool} {a b : Vertex} {k : ℕ} (h : Walk aug a b k) :
    layer aug a + k ≤ layer aug b := by
  induction h with
  | start => simp
  | step e he ha hb _ ih =>
    have g := rising aug e he
    rw [ha,hb] at g
    omega

lemma maxDepth (aug : Bool) (a b : Vertex) (k : ℕ) (h : Walk aug a b k) :
    k ≤ 9 + aug.toNat := by
  have g : layer aug b ≤ 9 + aug.toNat := by cases b <;> cases aug <;> decide
  have := lengthBound h
  omega

lemma main_step {aug : Bool} {w : Wire} {b : Vertex} {k : ℕ}
    (hw : w ∈ oldWires) (h : Walk aug (headV w) b k) : Walk aug (tailV w) b (k+1) := by
  have hm : mainArc w ∈ base :=
    List.mem_flatMap.mpr ⟨w,hw,List.mem_cons_self⟩
  exact Walk.step (mainArc w) (by cases aug; exact hm; exact List.mem_cons_of_mem _ hm) rfl rfl h

lemma fan_step {aug : Bool} {w u : Wire} {b : Vertex} {k : ℕ}
    (hw : w ∈ oldWires) (hu : u ∈ parents w) (hne : u ≠ .J)
    (h : Walk aug (tailV w) b k) : Walk aug (headV u) b (k+1) := by
  let e : Arc := ⟨headV u, tailV w, width u⟩
  have hm : e ∈ base := List.mem_flatMap.mpr ⟨w,hw,List.mem_cons_of_mem _
    (List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨hu,by simp [hne]⟩,rfl⟩)⟩
  exact Walk.step e (by cases aug; exact hm; exact List.mem_cons_of_mem _ hm) rfl rfl h

lemma pathTail (aug : Bool) : Walk aug .aA .tL 7 := by
  apply main_step (w := .A) (by decide)
  apply fan_step (w := .FC) (u := .A) (by decide) (by decide) (by decide)
  apply main_step (w := .FC) (by decide)
  apply fan_step (w := .ZC) (u := .FC) (by decide) (by decide) (by decide)
  apply main_step (w := .ZC) (by decide)
  apply fan_step (w := .IC) (u := .ZC) (by decide) (by decide) (by decide)
  apply main_step (w := .IC) (by decide)
  exact Walk.start _

lemma basePath : Walk false .sL .tL 9 := by
  apply main_step (w := .X) (by decide)
  apply fan_step (w := .A) (u := .X) (by decide) (by decide) (by decide)
  exact pathTail false

lemma augPath : Walk true .sL .tL 10 := by
  apply main_step (w := .X) (by decide)
  apply fan_step (w := .V) (u := .X) (by decide) (by decide) (by decide)
  exact Walk.step (mainArc .J) List.mem_cons_self rfl rfl (pathTail true)

end TwoUnicast.Graph
