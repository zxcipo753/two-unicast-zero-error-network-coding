module

public import TwoUnicast.Wiring

@[expose] public section
noncomputable section
namespace TwoUnicast.One
open SpecDefs
open scoped Classical

variable {G : SingleNet} {n : ℕ} (c : Single G n)

/-- Keep all successful messages. Off the retained inputs, the identity
decoder need never be used. The local functions on realizable tuples
are single-valued by the two dependence conditions. -/
def restrictGood (h : (success c).Nonempty) : Single G n where
  M := ↥(success c)
  nm := h.to_subtype
  A := c.A
  size := c.size
  send e x := c.send e x.val
  rule e x y he hu := c.rule e x.val y.val (fun t => congrArg Subtype.val (he t)) hu
  read := id
  decode x y he hu := by
    have hx : c.read x.val = x.val := (Finset.mem_filter.mp x.property).2
    have hy : c.read y.val = y.val := (Finset.mem_filter.mp y.property).2
    exact Subtype.ext (hx.symm.trans ((c.decode x.val y.val
      (fun t => congrArg Subtype.val (he t)) hu).trans hy))

lemma oneBit {m k : ℕ} (hm : 0 < m) (h : (m:ℝ) ≤ 2*k) :
    Real.logb 2 m ≤ 1 + Real.logb 2 k := by
  have hk : 0 < (k : ℝ) := by
    linarith [show (0:ℝ) < m by exact_mod_cast hm]
  apply (Real.logb_le_logb_of_le (by norm_num) (by positivity) h).trans
  rw [Real.logb_mul (by norm_num) hk.ne', Real.logb_self_eq_one (by norm_num)]

lemma expurgation (h : (Fintype.card c.M : ℝ) ≤ 2 * (success c).card) :
    ∃ d : Single G n, (∀ x, d.read x = x) ∧ Fintype.card d.M = (success c).card ∧
      Real.logb 2 (Fintype.card c.M) ≤ 1 + Real.logb 2 (Fintype.card d.M) := by
  have m := Fintype.card_pos (α := c.M)
  have k : (0:ℝ) < (success c).card := by
    linarith [show (0:ℝ) < Fintype.card c.M by positivity]
  have ne := Finset.card_pos.mp (Nat.cast_pos.mp k)
  have e : Fintype.card (restrictGood c ne).M = (success c).card := Fintype.card_coe _
  exact ⟨restrictGood c ne, fun _ => rfl, e, by rw [e]; exact oneBit m h⟩

lemma large {ε : ℝ} (he : 0 < ε) (t : ℝ) : ∃ N : ℕ, ∀ n ≥ N, t ≤ ε*n := by
  obtain ⟨N,hN⟩ := exists_nat_gt (t / ε)
  refine ⟨N,fun n hn => ?_⟩
  rw [mul_comm, ← div_le_iff₀ he]
  exact hN.le.trans (Nat.cast_le.mpr hn)

theorem minimal (G : SingleNet) : singleRegion G false = singleRegion G true := by
  unfold singleRegion
  apply congrArg closure
  ext r
  constructor
  · rintro ⟨hr,h⟩
    refine ⟨hr,fun ε he N => ?_⟩
    obtain ⟨k,hk⟩ := large (half_pos he) 1
    obtain ⟨n,hn,hp,c,hc,hR⟩ :=
      h (min (ε/2) (1/2)) (by positivity) (max N k)
    have h1 := hk n (le_of_max_le_right hn)
    have hw := show (1 - min (ε/2) (1/2)) * (Fintype.card c.M : ℝ) ≤ (success c).card from hc
    have h2 : (Fintype.card c.M : ℝ) ≤ 2 * (success c).card := by
      have hb : (1:ℝ)/2 ≤ 1 - min (ε/2) (1/2) := by
        linarith only [min_le_right (ε/2) (1/2 : ℝ)]
      linarith only [hw, mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) (Fintype.card c.M))]
    obtain ⟨d,hd,_,ht⟩ := expurgation c h2
    refine ⟨n,le_of_max_le_left hn,hp,d,hd,?_⟩
    unfold rate at hR ⊢
    simp only [Nat.cast_ofNat] at hR ⊢
    rw [le_div_iff₀ (Nat.cast_pos.mpr hp)] at hR ⊢
    linarith only [hR,h1,ht,mul_le_mul_of_nonneg_right
      (min_le_left (ε/2) (1/2 : ℝ)) (Nat.cast_nonneg (α := ℝ) n)]
  · rintro ⟨hr,h⟩
    refine ⟨hr,fun ε he N => ?_⟩
    obtain ⟨n,hn,hp,c,hc,hR⟩ := h ε he N
    refine ⟨n,hn,hp,c,?_,hR⟩
    have ok : ∀ x, c.read x = x := hc
    change (1-ε) * (Fintype.card c.M : ℝ) ≤ (success c).card
    simp only [success,ok,Finset.filter_true,Finset.card_univ]
    exact mul_le_of_le_one_left (by positivity) (by linarith)

end TwoUnicast.One
