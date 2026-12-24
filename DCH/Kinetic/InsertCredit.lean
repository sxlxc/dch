module

public import DCH.Kinetic.InsertValid

/-! A single potential pays primary joins, the secondary store and future
scans. It yields the public insertion bound during a fixed-degree epoch. -/

@[expose] public section

noncomputable section

namespace DCH.Kinetic

open Rebuild Tournament

def issue {K H D} (P : Primary K) (A : Instance H D) (h B : ℕ) :=
  9*storeCharge A (2*B)+14*h+13+2*P.factor+scanUnit A B h

def Layer.credit {K H D h} {A : Instance H D} {t} (P : Primary K) (s : Layer K A t h) (p d B : ℕ) :=
  let bs := rankData s.blocks.get s.ranks
  mass P.bank bs + (joinUnit P p + issue P A h B)*reserve P.weight d bs +
    scanUnit A B h * mass (fun k => (unseen (P.lines k) t).card) bs +
    storeCredit A (2*B) s.secondary.metadata s.secondary.heap.data

theorem levels_paid {ι} (g : ℕ) (big : 2 ≤ g) (bs : Buckets ι) : (plan g bs).levels ≤ (plan g bs).retired.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [plan]; split
    · simp
    next hn => simp only [List.length_append]; omega

theorem insertion_credit {K H D h} (P : Primary K) {A : Instance H D} {t} (s : Layer K A t h)
    (ok : s.OK P) (a : Point) (fresh : a ∉ s.live P) (p d B : ℕ) (large : 1 ≤ p)
    (cap : s.ranks.flatten.length ≤ B) (room : ∀ i, ((plan (2^p) s.ranks).finish i).flatten.length ≤ B)
    (allocated : B ≤ s.ranks.flatten.length + s.free.length)
    (fit : ∀ b ∈ s.ranks, b.length < 2^p)
    (height : (carry P (2^p) (P.singleton a).ret (rankData s.blocks.get s.ranks)).buckets.length ≤ d+1) :
    ∃ next, (s.insert P (2^p) a).ret = some next ∧ next.OK P ∧ next.live P = insert a (s.live P) ∧
      (s.insert P (2^p) a).time + next.credit P p d B ≤ s.credit P p d B +
        (joinUnit P p+issue P A h B)*(d+1)+2^p+P.factor+2 := by
  let g := 2^p
  let sel := plan g s.ranks
  let bs := rankData s.blocks.get s.ranks
  let x := (P.singleton a).ret
  let z := carry P g x bs
  let run := s.insert P g a
  let ph := readCarry P g s.blocks x s.ranks
  let U := scanUnit A B h
  let I := issue P A h B
  let W := joinUnit P p+I
  let S (k : K) := (unseen (P.lines k) t).card
  obtain ⟨v,hv,live,shape,work,okv⟩ := insert_observed P s ok a fresh g B cap room allocated
  refine ⟨v,hv,okv,live,?_⟩
  have sep : Apart P (x::bs.flatten) := by
    refine List.pairwise_cons.mpr ⟨?_,ok.apart⟩
    intro k hk; rw [show P.lines x = {a} from P.leaf_set a,Finset.disjoint_singleton_left]
    exact fun hm => fresh ((mem_blockUnion ..).2 ⟨k,hk,hm⟩)
  have fitb : ∀ b ∈ bs, b.length < 2^p := by
    intro b hb; obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb; simpa using fit v hv
  have prim := insert_primary P p a bs ok.positive fitb d I height
  change (P.singleton a).time + z.time + (mass P.bank z.buckets + W*reserve P.weight d z.buckets)
    + I*P.weight z.entry ≤ (mass P.bank bs+W*reserve P.weight d bs)+W*(d+1)+g+P.factor+2 at prim
  have ⟨selEq,entryEq,timeEq⟩ := readCarry_spec P g s.blocks x s.ranks
  change ph.selection = sel at selEq
  change ph.entry = z.entry at entryEq
  change ph.time = z.time+(h+2)*ph.selection.retired.length at timeEq
  change run.time+storeCredit A (2*B) v.secondary.metadata v.secondary.heap.data ≤
    (P.singleton a).time+ph.time+storeCredit A (2*B) s.secondary.metadata s.secondary.heap.data+
      (9*storeCharge A (2*B)+13*h+8)*(ph.selection.retired.length+1)+ph.selection.levels+
      P.factor*logBudget (P.weight ph.entry) at work
  rw [timeEq,selEq,entryEq] at work
  have ident : sel.retired.map s.blocks.get = z.retired := plan_retired P g s.blocks.get x s.ranks
  have len : sel.retired.length = z.retired.length := by simpa using congrArg List.length ident
  obtain ⟨tail,prior,final⟩ := carry_partition P g x bs
  change bs.flatten = z.retired++tail at prior
  change z.buckets.flatten = z.entry::tail at final
  have num : z.retired.length ≤ massOf P.weight z.retired := by
    simpa [massOf] using List.sum_le_sum (l := z.retired) (f := fun _ => 1) (g := P.weight)
      (fun k hk => ok.positive k (prior ▸ List.mem_append_left _ hk))
  have wt : P.weight z.entry = 1+massOf P.weight z.retired := by
    simpa only [show P.weight x = 1 from P.leaf_weight _] using (carry_entry P g x bs sep).2
  have room' : sel.retired.length+1 ≤ P.weight z.entry := by omega
  have lv : sel.levels ≤ sel.retired.length := levels_paid g (Nat.pow_le_pow_right (by decide : 0 < 2) large) s.ranks
  have lg : logBudget (P.weight z.entry) ≤ 2*P.weight z.entry := by
    have pow := Nat.lt_two_pow_self (n := P.weight z.entry)
    have h := Nat.clog_le_of_le_pow (b := 2) (x := P.weight z.entry+1) (y := P.weight z.entry) (by omega)
    unfold logBudget; omega
  have sc : S z.entry ≤ P.weight z.entry := (Finset.card_le_card (by
    intro q hq; exact (mem_unseen.mp hq).1 : unseen (P.lines z.entry) t ⊆ P.lines z.entry)).trans (P.fit _)
  have workcap : (h+2)*sel.retired.length + (9*storeCharge A (2*B)+13*h+8)*(sel.retired.length+1)+sel.levels+
      P.factor*logBudget (P.weight z.entry) + U*S z.entry ≤ I*P.weight z.entry := by
    have e₁ := Nat.mul_le_mul_left (h+2) (Nat.le_trans (Nat.le_succ _) room')
    have e₂ := Nat.mul_le_mul_left (9*storeCharge A (2*B)+13*h+8) room'
    have e₃ := Nat.mul_le_mul_left P.factor lg
    have e₄ := Nat.mul_le_mul_left U sc
    change _ ≤ (9*storeCharge A (2*B)+14*h+13+2*P.factor+U)*P.weight z.entry
    nlinarith
  have scan : mass S z.buckets ≤ mass S bs + S z.entry := by
    simp [mass,prior,final]; omega
  have scans := Nat.mul_le_mul_left U scan
  rw [Nat.mul_add] at scans
  have vv : rankData v.blocks.get v.ranks = z.buckets := shape
  unfold Layer.credit
  rw [vv]
  change run.time + (mass P.bank z.buckets + W*reserve P.weight d z.buckets+
    U*mass S z.buckets+storeCredit A (2*B) v.secondary.metadata v.secondary.heap.data) ≤
    (mass P.bank bs + W*reserve P.weight d bs+U*mass S bs+storeCredit A (2*B) s.secondary.metadata s.secondary.heap.data)+
      W*(d+1)+g+P.factor+2
  omega

end DCH.Kinetic
