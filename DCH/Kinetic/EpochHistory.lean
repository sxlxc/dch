module

public import DCH.Kinetic.EmptyEpoch

/-! Historical epoch invariants provide the capacity, rank, and positive
weight conditions needed by every layer operation. -/

@[expose] public section

noncomputable section

namespace DCH.Kinetic

open Tournament Rebuild

def EpochHistory {K H D t h} {A : Instance H D} (P : Primary K) (g n : ℕ) (s : Layer K A t h) : Prop :=
  s.ranks.map List.length = Blocks.schedule g n ∧ mass P.weight (rankData s.blocks.get s.ranks) = n

theorem empty_history {K H D} (P : Primary K) (A : Instance H D) (t : ℝ) (h g : ℕ) :
    EpochHistory P g 0 (emptyLayer P A t h) := ⟨rfl,rfl⟩

theorem allocated_epoch {K H D t h} {A : Instance H D} (P : Primary K) (s : Layer K A t h) (ok : s.OK P) :
    s.ranks.flatten.length + s.free.length = 2^h := by
  have eq : (s.ranks.flatten++s.free).toFinset = (routes h).toFinset := by
    ext i; simp only [List.mem_toFinset]; exact iff_of_true (ok.complete i) (route_mem i)
  have a := congrArg Finset.card eq
  rw [List.toFinset_card_of_nodup ok.distinct,List.toFinset_card_of_nodup (routes_nd _),List.length_append,routes_len] at a
  exact a

theorem epoch_fit {K H D t j} {A : Instance H D} (P : Primary K) (s : Layer K A t (epochHeight j))
    (ok : s.OK P) (n : ℕ) (hist : EpochHistory P (degree j) n s) (large : 256 ≤ j)
    (size : n+1 ≤ 2^(j+1)) (a : Point) :
    s.ranks.flatten.length ≤ blockCap j ∧
      (∀ i, ((plan (degree j) s.ranks).finish i).flatten.length ≤ blockCap j) ∧
      blockCap j ≤ s.ranks.flatten.length+s.free.length ∧
      (∀ b ∈ s.ranks, b.length < degree j) ∧
      (carry P (degree j) (P.singleton a).ret (rankData s.blocks.get s.ranks)).buckets.length ≤ rankBudget j+1 := by
  let g := degree j
  let p := degreeLog j
  let x := (P.singleton a).ret
  let bs := rankData s.blocks.get s.ranks
  let z := carry P g x bs
  let sel := plan g s.ranks
  have big := (epoch_scales large).1
  have two : 2 ≤ g := Nat.pow_le_pow_right (by decide : 0<2) big
  have shape : z.buckets.map List.length = Blocks.schedule g (n+1) := by
    rw [show z.buckets = _ from carry_buckets P g x bs,push_counts]
    have prior : bs.map List.length = s.ranks.map List.length := by simp [bs,rankData,Function.comp_def]
    rw [prior,hist.1]; rfl
  have counts := (epoch_blocks (n := n+1) large size).1
  obtain ⟨height,_⟩ := Blocks.rank_bound two (n+1)
  have lg : Nat.log g (n+1) ≤ (j+1)/p := by
    simpa [g,p,degree,Nat.log_pow (by decide : 1<2)] using Nat.log_mono_right (b := g) size
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [List.length_flatten,hist.1]; exact (epoch_blocks large (n := n) (by omega)).1
  · intro i
    rw [List.length_flatten,plan_shape P g s.blocks.get x s.ranks i,shape]; exact counts
  · rw [allocated_epoch P s ok]; exact Nat.le_pow_clog (by decide) _
  · intro b hb; apply (Blocks.schedule_spec two n).1
    rw [←hist.1]; exact List.mem_map_of_mem hb
  · change z.buckets.length ≤ rankBudget j+1
    rw [←shape,List.length_map] at height
    unfold rankBudget; change _ ≤ 1+(j+1)/p+1; omega

theorem inserted_history {K H D t h} {A : Instance H D} (P : Primary K) (g n : ℕ) (s v : Layer K A t h)
    (a : Point) (ok : s.OK P) (hist : EpochHistory P g n s) (run : (s.insert P g a).ret = some v) :
    EpochHistory P g (n+1) v := by
  let bs := rankData s.blocks.get s.ranks
  let x := (P.singleton a).ret
  have phy := readCarry_spec P g s.blocks x s.ranks
  let sel := plan g s.ranks
  cases pick : sel.retired++s.free with
  | nil =>
    have impossible : (s.insert P g a).ret = none := by
      simp only [Layer.insert,show (P.singleton a).ret = x from rfl,phy.1,phy.2.1]
      rw [show (plan g s.ranks).retired++s.free = [] from pick]
    simp [impossible] at run
  | cons r avail =>
    let z := carry P g x bs
    have fields : v.ranks = sel.finish r ∧
        v.blocks = (Layer.putBlock P s.blocks sel.retired r z.entry).ret := by
      simp only [Layer.insert,show (P.singleton a).ret = x from rfl,phy.1,phy.2.1] at run
      rw [show (plan g s.ranks).retired++s.free = r::avail from pick] at run
      injection run with eqV; subst v; exact ⟨rfl,rfl⟩
    have final := (finish_valid P g s.blocks x s.ranks s.free ok.distinct r avail pick).1
    have inc : (rankData s.blocks.get s.ranks).map List.length = s.ranks.map List.length := by
      simp [rankData,Function.comp_def]
    constructor
    · rw [fields.1,plan_shape P g s.blocks.get x s.ranks r,carry_buckets,push_counts,inc,hist.1]; rfl
    · rw [fields.1,fields.2,final,carry_buckets,push_mass _ _ _ (group_weight P),
        show P.weight x = 1 from P.leaf_weight a,hist.2,Nat.add_comm]

end DCH.Kinetic
