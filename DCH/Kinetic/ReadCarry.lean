module

public import DCH.Kinetic.RankSlots

/-! Realize a carry in a changeable cache of block stores. A deletion updates
one cached store; the next carry reads the updated stores only at full ranks. -/

@[expose] public section

noncomputable section

namespace DCH.Kinetic

open Tournament

structure PhysicalCarry (K : Type) (h : ℕ) where
  selection : Plan (Route h)
  entry : K
  time : ℕ

def readCarry {K h} (P : Primary K) (g : ℕ) (c : Cache K h) (x : K) :
    Buckets (Route h) → PhysicalCarry K h
  | [] => ⟨⟨[],0,[],[]⟩,x,1⟩
  | b::bs =>
    if b.length+1 < g then ⟨⟨[],0,b,bs⟩,x,b.length+2⟩
    else
      let j := group P (x::b.map c.get)
      let tail := readCarry P g c j.ret bs
      let p := tail.selection
      ⟨⟨b++p.retired,p.levels+1,p.first,p.tail⟩,tail.entry,j.time+tail.time+(h+4)*b.length+2⟩

theorem readCarry_spec {K h} (P : Primary K) (g : ℕ) (c : Cache K h) (x : K) (bs : Buckets (Route h)) :
    let physical := readCarry P g c x bs
    let spec := carry P g x (rankData c.get bs)
    physical.selection = plan g bs ∧ physical.entry = spec.entry ∧
      physical.time = spec.time + (h+2)*physical.selection.retired.length := by
  induction bs generalizing x with
  | nil => simp [readCarry,carry,rankData,plan]
  | cons b bs ih =>
    simp only [readCarry,carry,rankData,List.map_cons,List.length_map,plan]
    split
    · simp
    · let k := (group P (x::b.map c.get)).ret
      obtain ⟨hp,he,ht⟩ := ih k
      change _ = _ ∧ (readCarry P g c k bs).entry = _ ∧ _
      refine ⟨by simp [←hp,k],he,?_⟩
      change (group P (x::b.map c.get)).time + (readCarry P g c k bs).time + _ + 2 =
        (group P (x::b.map c.get)).time + (carry P g k (rankData c.get bs)).time + _ +2+
        (h+2)*(b++(readCarry P g c k bs).selection.retired).length
      rw [ht,List.length_append,Nat.mul_add]; ring

theorem allocate_partition {ι} (g : ℕ) (bs : Buckets ι) (free : List ι) (i : ι) (next : List ι)
    (chosen : (plan g bs).retired++free = i::next) :
    (((plan g bs).finish i).flatten++next).Perm (bs.flatten++free) := by
  let p := plan g bs
  let keep := p.first++p.tail.flatten
  have old : bs.flatten = p.retired++keep := by simpa [p,keep,List.append_assoc] using plan_partition g bs
  have fresh : (p.finish i).flatten = i::keep := flatten_finish p i
  change ((p.finish i).flatten++next).Perm _
  rw [old,fresh]
  have h₁ : ((i::keep)++next).Perm (keep++(i::next)) := List.perm_middle.symm
  rw [←chosen] at h₁
  apply h₁.trans
  rw [←List.append_assoc]
  exact List.perm_append_comm.append_right _

end DCH.Kinetic
