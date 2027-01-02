module

public import TwoUnicast.Cuts
public import TwoUnicast.Delivery
public import TwoUnicast.Rows

@[expose] public section
noncomputable section
namespace TwoUnicast.Regions
open SpecDefs
open scoped Classical

variable {η : ℝ} {n : ℕ}

lemma fixTape (r : RandomBlock η n) : ∃ t, err (r.run t) ≤ tapeError r := by
  let count (t : r.Tape) := (Finset.univ.filter (failed (r.run t))).card
  have h : ∃ k, ∃ t, count t = k := ⟨_,Classical.arbitrary _,rfl⟩
  obtain ⟨a,ha⟩ := Nat.find_spec h
  refine ⟨a, ?_⟩
  calc
    _ = r.mean (fun _ => err (r.run a)) := (r.const _).symm
    _ ≤ _ := by
      apply r.mono
      intro b
      change (count a : ℝ) / Fintype.card ((r.run a).L × (r.run a).R) ≤
        (count b : ℝ) / Fintype.card ((r.run b).L × (r.run b).R)
      rw [Fintype.card_prod,Fintype.card_prod,r.leftSize a b,r.rightSize a b,ha]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.find_min' h ⟨b,rfl⟩)) (by positivity)

lemma fixExact (r : RandomBlock η n) (e : tapeError r = 0) : ∃ t, exactCode (r.run t) := by
  obtain ⟨t,h⟩ := fixTape r
  rw [e] at h
  exact ⟨t,(Cuts.noError _).mpr (le_antisymm h (by unfold err; positivity))⟩

lemma blockSum (c : Block 0 n) (hn : 0 < n) (h : exactCode c) :
    rate n (Fintype.card c.L) + rate n (Fintype.card c.R) ≤ 336 - 1/26 := by
  have e := Net.finiteGap c h
  rw [delta, Real.logb_mul (by positivity) (by positivity)] at e
  rw [rate, rate, ← add_div,div_le_iff₀ (Nat.cast_pos.mpr hn)]
  simp only [Nat.cast_ofNat] at e ⊢
  linarith only [e]

lemma closedGap : region 0 true ⊆ {r | r.1 + r.2 ≤ 336 - 1/26} := by
  apply closure_minimal _ (isClosed_le (continuous_fst.add continuous_snd) continuous_const)
  intro r hr
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨n,_,hn,c,h,l,u⟩ := hr.2.2 (ε/2) (half_pos he) 1
  change r.1 + r.2 ≤ 336 - 1/26 + ε
  linarith only [l,u,blockSum c hn h]

lemma lowRate {x ε : ℝ} {k : ℕ} (hk : 0 < k) (h : x - ε ≤ rate n k)
    (hn : 0 < n) (he : 1 ≤ ε*n) {p : ℝ} (hp : p ≤ 1/2)
    (c : (1-p) * k ≤ (2:ℝ)^(168*n)) : x ≤ 168 + 2*ε := by
  have a : (k : ℝ) ≤ 2 * (2:ℝ)^(168*n) := by
    linarith only [mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) k),c]
  have b := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) a
  rw [Real.logb_mul (by norm_num) (by positivity),Real.logb_pow,Real.logb_self_eq_one (by norm_num),
      Nat.cast_mul,Nat.cast_ofNat] at b
  rw [rate,Nat.cast_ofNat,le_div_iff₀ (Nat.cast_pos.mpr hn)] at h
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hn : (0:ℝ) < n)
  linarith only [b,h,he]

lemma box (η : ℝ) (z : Bool) : region η z ⊆ {r | r.1 ≤ 168 ∧ r.2 ≤ 168} := by
  apply closure_minimal _ ((isClosed_le continuous_fst continuous_const).inter
    (isClosed_le continuous_snd continuous_const))
  intro r hr
  have u : ∀ ε : ℝ, 0 < ε → r.1 ≤ 168 + ε ∧ r.2 ≤ 168 + ε := by
    intro ε he
    let t := min (ε/2) (1/2)
    have ht : 0 < t := by unfold t; positivity
    obtain ⟨k,hk⟩ := One.large ht 1
    obtain ⟨n,hk',hn,c,h,l,b⟩ := hr.2.2 t ht k
    have he' : err c ≤ 1/2 := by
      cases z
      · exact le_trans (show err c ≤ t from h) (min_le_right _ _)
      · rw [(Cuts.noError c).mp h]; norm_num
    have m : 168 + 2*t ≤ 168 + ε := by linarith only [show t ≤ ε/2 from min_le_left _ _]
    exact ⟨(lowRate Fintype.card_pos l hn (hk _ hk') he' (Cuts.cutBounds c).1).trans m,
      (lowRate Fintype.card_pos b hn (hk _ hk') he' (Cuts.cutBounds c).2).trans m⟩
  exact ⟨le_of_forall_pos_le_add fun ε e => (u ε e).1,
    le_of_forall_pos_le_add fun ε e => (u ε e).2⟩

lemma rateBits (n N : ℕ) : rate N (2^(168*n)) = 168*n / (N:ℝ) := by
  simp only [rate, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Nat.cast_mul,
    Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2), mul_one]

lemma vanishing : corner ∈ region 0 false := by
  apply subset_closure
  refine ⟨by norm_num [corner, Nat.cast_ofNat],by norm_num [corner, Nat.cast_ofNat],?_⟩
  intro ε he N
  obtain ⟨k,hk⟩ := exists_nat_gt (-27 * Real.logb 2 ε)
  let n := max (max k N) 1
  have hn : 0 < n := by unfold n; omega
  have eq : 168 - ε ≤ rate n (2^(168*n)) := by
    rw [rateBits, mul_div_cancel_right₀ _ (by positivity : (n:ℝ) ≠ 0)]
    linarith
  obtain ⟨c,hl,hr,hc⟩ := Field.plainBlock n hn
  refine ⟨n,by unfold n; omega,hn,c,?_,hl.symm ▸ eq,hr.symm ▸ eq⟩
  apply hc.trans
  calc
    _ ≤ (2:ℝ) ^ (Real.logb 2 ε) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have g : (k:ℝ) ≤ n := Nat.cast_le.mpr (by unfold n; omega)
      linarith
    _ = _ := Real.rpow_logb (by norm_num) (by norm_num) he

lemma coordinated (hη : 0 < η) : corner ∈ region η true := by
  apply subset_closure
  refine ⟨by norm_num [corner, Nat.cast_ofNat],by norm_num [corner, Nat.cast_ofNat],?_⟩
  intro ε he N
  obtain ⟨k,hk⟩ := One.large hη 9
  obtain ⟨j,hj⟩ := One.large he 168
  let n := k+j+N+1
  obtain ⟨c,hl,hr,_,hc⟩ := Field.augmentedBlock η n (by unfold n; omega)
    (hk _ (by unfold n; omega))
  have eq : 168 - ε ≤ rate (n+1) (2^(168*n)) := by
    rw [rateBits, le_div_iff₀ (by positivity : (0:ℝ) < ((n+1:ℕ):ℝ))]
    have b := hj (n+1) (by unfold n; omega)
    push_cast at *
    linarith only [b]
  refine ⟨n+1,by unfold n; omega,by omega,c,hc,?_,?_⟩
  · rw [hl]; exact eq
  · rw [hr]; exact eq

lemma excluded : corner ∉ region 0 true := by
  intro h
  have b : corner.1 + corner.2 ≤ 336 - 1/26 := closedGap h
  norm_num [corner, Nat.cast_ofNat] at b

def emptyProgram (n : ℕ) : Program Unit Unit 0 n where
  v _ := ⊥
  size w := by
    rw [Net.budget0]
    refine ⟨Unit,inferInstance,fun _ => (),?_,?_⟩
    · exact le_antisymm bot_le (dep.mpr fun _ _ _ => rfl)
    · rw [show Fintype.card Unit = 1 by decide]
      exact Nat.one_le_pow _ _ (by decide)
  rule _ := bot_le

def emptyBlock (n : ℕ) : Block 0 n where
  L := Unit
  R := Unit
  net := emptyProgram n
  left := Prod.fst
  right := Prod.snd
  dl := dep.mpr fun _ _ _ => sameObs.mpr (Subsingleton.elim _ _)
  dr := dep.mpr fun _ _ _ => sameObs.mpr (Subsingleton.elim _ _)

lemma baseNonempty : (sums 0).Nonempty := by
  have z : ((0,0) : ℝ × ℝ) ∈ region 0 true := by
    apply subset_closure
    refine ⟨le_rfl,le_rfl,fun ε he N => ⟨N+1,by omega,by omega,emptyBlock _,?_,?_,?_⟩⟩
    · exact fun _ => ⟨rfl,rfl⟩
    all_goals
      change 0 - ε ≤ rate (N+1) (Fintype.card Unit)
      simp [rate,he.le]
  exact ⟨_,(0,0),z,rfl⟩

lemma baseSum : sumCapacity 0 ≤ 336 - 1/26 := by
  apply csSup_le baseNonempty
  rintro _ ⟨r,h,rfl⟩
  exact closedGap h

lemma positiveSum (hη : 0 < η) : sumCapacity η = 336 := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨corner,coordinated hη,by norm_num [corner, Nat.cast_ofNat]⟩,?_⟩
  rintro _ ⟨r,h,rfl⟩
  have := box η true h
  change r.1 + r.2 ≤ 336
  linarith only [this.1,this.2]

lemma jump (hη : 0 < η) : 1/26 ≤ sumCapacity η - sumCapacity 0 := by
  rw [positiveSum hη]
  linarith only [baseSum]

end TwoUnicast.Regions
