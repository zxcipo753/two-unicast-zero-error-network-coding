module

public import TwoUnicast.Bound

@[expose] public section
noncomputable section
namespace TwoUnicast
open SpecDefs

variable {Ω Γ L R : Type} {n : ℕ} {η : ℝ}

lemma pack_le {v : Wire → Var Ω} {D : Var Ω} {l : List Wire} :
    pack v l ≤ D ↔ ∀ w ∈ l, v w ≤ D := by
  induction l with
  | nil => simp [pack]
  | cons a l ih =>
    cases l with
    | nil => simp [pack]
    | cons b l => simp only [pack, sup_le_iff, List.forall_mem_cons] at *
                  rw [ih]

lemma pack_mono {v u : Wire → Var Ω} (e : ∀ w, u w ≤ v w) (l : List Wire) :
    pack u l ≤ pack v l :=
  pack_le.mpr fun w hw => (e w).trans (pack_le.mp le_rfl w hw)

lemma physical_iff (v : Wire → Var (L × R)) : Physical η n v ↔
    (∀ w, Fits (v w) (budget η n w)) ∧ ∀ w, v w ≤ input v w := by
  constructor
  · rintro ⟨size, copy, c, _, _, rule⟩
    refine ⟨size, fun w => (rule w).trans ?_⟩
    unfold input
    split
    · exact le_rfl
    · exact le_rfl
    · exact pack_mono (fun u => (c w u).1) _
  · rintro ⟨h,g⟩
    exact ⟨h, fun _ => v, fun _ u => ⟨le_rfl,h u⟩, fun _ => rfl, rfl, g⟩

lemma fixed {X : Var Ω} (h : Fits X 1) : X = ⊥ := by
  obtain ⟨A,i,f,rfl,t⟩ := h
  have := Fintype.card_le_one_iff_subsingleton.mp t
  exact le_bot_iff.mp (dep.mpr fun _ _ _ => sameObs.mpr (Subsingleton.elim _ _))

lemma pairSplice (L R : Type) :
    Law.Splices (obs (@Prod.fst L R)) (obs Prod.snd) :=
  ⟨fun a b => (a.1,b.2), fun _ _ => ⟨rfl,rfl⟩⟩

lemma nonemptyLaw [Fintype Γ] (P : Law Γ) : Nonempty Γ := by
  by_contra! h
  have t := P.total
  simp at t

namespace Net
variable (c : Block 0 n)

abbrev v := c.net.v
abbrev l := obs (@Prod.fst c.L c.R)
abbrev r := obs (@Prod.snd c.L c.R)
abbrev μ := Law.uniform (c.L × c.R)

lemma budget0 (n : ℕ) (w : Wire) : budget 0 n w = 2 ^ (width w * n) := by
  by_cases h : w = .J
  · subst w
    simp [budget, width, Nat.cast_ofNat]
  · simp [budget, h]

lemma word (w : Wire) : Fits (v c w) (2 ^ (width w * n)) := by
  rw [← budget0]
  exact c.net.size w

lemma pullFits {X : Var Ω} {k : ℕ} (f : Γ → Ω) (h : Fits X k) : Fits (pull f X) k := by
  obtain ⟨A,i,g,rfl,ht⟩ := h
  exact ⟨A,i,g ∘ f,rfl,ht⟩

lemma listBits [Fintype Γ] (P : Law Γ) (f : Γ → c.L × c.R) (s : List Wire) :
    P.H (pull f (pack (v c) s)) ≤ ((s.map width).sum : ℝ) * n := by
  let : Nonempty Γ := nonemptyLaw P
  have cap (w) : P.H (pull f (v c w)) ≤ (width w : ℝ) * n := by
    simpa only [Nat.cast_mul] using P.cap (pullFits f (word c w))
  induction s with
  | nil =>
    change P.H ⊥ ≤ _
    simp [Law.H_bot]
  | cons a t ih =>
    cases t with
    | nil => simpa [pack] using cap a
    | cons b t =>
      have m : P.H (pull f (pack (v c) (a :: b :: t))) ≤ P.H (pull f (v c a)) +
          P.H (pull f (pack (v c) (b :: t))) := P.split le_rfl
      apply m.trans
      simpa only [List.map_cons, List.sum_cons, Nat.cast_add, add_mul] using add_le_add (cap a) ih

lemma bits (s : List Wire) (k : ℕ) (e : (s.map width).sum = k) :
    (μ c).H (pack (v c) s) ≤ (k : ℝ) * n := by
  subst k
  exact listBits c (μ c) id s

lemma full : (μ c).H (l c ⊔ r c) = 336*n - delta c := by
  have e : l c ⊔ r c = obs id := by
    apply le_antisymm
    · exact dep.mpr fun x y h => by
        have eq : x = y := h
        rw [eq]
        exact sameRefl _ _
    · exact dep.mpr fun _ _ h => sameObs.mpr (Prod.ext (joinSame.mp h).1 (joinSame.mp h).2)
  rw [e, μ, Law.H_full, Fintype.card_prod, Nat.cast_mul, delta]
  simp only [Nat.cast_ofNat]
  ring

lemma noIndex : v c .J = ⊥ := fixed (by simpa [width] using word c .J)

lemma aLocal : v c .A ≤ v c .C ⊔ v c .X := by
  have h : v c .A ≤ v c .C ⊔ (v c .X ⊔ v c .J) := c.net.rule .A
  rwa [noIndex, sup_bot_eq] at h

lemma decL (h : exactCode c) : l c ≤ pack (v c) sinkL := by
  have e : c.left = Prod.fst := funext fun z => (h z).1
  unfold l; rw [← e]; exact c.dl

lemma decR (h : exactCode c) : r c ≤ pack (v c) sinkR := by
  have e : c.right = Prod.snd := funext fun z => (h z).2
  unfold r; rw [← e]; exact c.dr

end Net
end TwoUnicast
