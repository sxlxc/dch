module

public import DCH.Parametric.CatalogDeleteCredit

/-! A catalog epoch, its stable external handles, and its two total update
operations. Proof-only epoch shadows witness the actual store returned
by the primary and chunk algorithms. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic Tournament ChainTree BlockState IntervalTree.Ledger
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ} {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {H : Type} {D : ℕ → ℕ} {j : ℕ}

structure Frame (hs : Merger.Spec ops rep φ C) (A : Instance H D) (j : ℕ) where
  epoch : Epoch hs A j
  chunks : Cache Tree (epochHeight j)
  fresh : ℕ
  valid : (Store.mk epoch.head chunks fresh).Valid (rankBudget j)

namespace Frame
variable {hs : Merger.Spec ops rep φ C} {A : Instance H D}

def store (s : Frame hs A j) := Store.mk s.epoch.head s.chunks s.fresh
def timeBank (s : Frame hs A j) := credit (primary hs) s.epoch.shadow
def chunkBank (s : Frame hs A j) := issueBank (primary hs) (rankBudget j) s.epoch.shadow

def empty (hs : Merger.Spec ops rep φ C) (A : Instance H D) (j base : ℕ) : Frame hs A j :=
  ⟨Epoch.start hs A j,Cache.filled none _,base,by
    intro i
    change Represents ((Cache.filled none _).get i) (((Cache.filled (primary hs).empty _).get i).lines) _
    simp only [Cache.get_filled]; exact empty_rep _⟩

theorem empty_banks (hs : Merger.Spec ops rep φ C) (A : Instance H D) (j base : ℕ) :
    (empty hs A j base).timeBank=0 ∧ (empty hs A j base).chunkBank=0 := by
  have z := (EpochState.empty_valid (primary hs) A j 0).2
  change 7*((EpochState.empty (primary hs) A j 0).credit (primary hs)+18*0)+72*0+32*0=0 ∧ 0=0
  simp [z]

def addFee (hs : Merger.Spec ops rep φ C) (A : Instance H D) (j : ℕ) := 24000*(A.factor+(primary hs).factor+1)*j
def eraseFee (hs : Merger.Spec ops rep φ C) (A : Instance H D) (j : ℕ) :=
  6000*(A.factor+(primary hs).factor+1)*(j+1)+7*A.factor*(D (2*blockCap j)+1)

structure Addition (s : Frame hs A j) (p : Point) where
  after : Frame hs A j
  data : Added rep (epochHeight j)
  returned : (s.store.add hs (degree j) (rankBudget j) p).ret=some data
  updated : data.store=after.store
  count : after.epoch.count=s.epoch.count+1
  geometry : after.epoch.lines=Insert.insert p s.epoch.lines
  reports : data.joins.Forall₂ (Matched (rankBudget j)) data.primary.births
  owner : ∃ c, after.epoch.head.directory.cells data.primary.address=some c ∧ c.line=p ∧ c.live=true
  call : ∀ cs, Laced data.primary.births cs → Call hs A j s.epoch (.singleton p::cs) [p] 0
    (s.epoch.head.insert hs (degree j) p).time after.epoch
  work : (s.store.add hs (degree j) (rankBudget j) p).time+after.timeBank ≤ s.timeBank+addFee hs A j
  issued : data.issues*rankBudget j+after.chunkBank ≤ s.chunkBank+7*rankBudget j

def add (s : Frame hs A j) (p : Point) (large : 256≤j) (room : s.epoch.count+1≤2^(j+1))
    (fresh : p ∉ s.epoch.lines) : Addition s p := Classical.choice <| by
  have pos : 0<rankBudget j := Nat.add_pos_left (by decide) _
  obtain ⟨v,z,done,head,good,lines,known,paired,headEq,raw,owner,issues,paid⟩ :=
    add_budget hs s.epoch.shadow s.chunks s.fresh (rankBudget j) s.valid pos s.epoch.count s.epoch.valid p fresh large room
  let e : Epoch hs A j := ⟨v,s.epoch.count+1,good,room⟩
  have storeEq : z.store=⟨e.head,z.store.chunks,z.store.fresh⟩ := by
    change z.store=⟨Head.project v,z.store.chunks,z.store.fresh⟩; rw [←head]
  let after : Frame hs A j := ⟨e,z.store.chunks,z.store.fresh,storeEq ▸ known⟩
  refine ⟨⟨after,z,done,storeEq,rfl,lines,paired,owner,?_,paid,by
    change z.issues*rankBudget j+issueBank (primary hs) (rankBudget j) v ≤ issueBank (primary hs) (rankBudget j) s.epoch.shadow+7*rankBudget j
    omega⟩⟩
  intro cs lace
  have eq : z.primary=⟨e.head,z.primary.address,z.primary.births⟩ := by
    change z.primary=⟨Head.project v,z.primary.address,z.primary.births⟩; rw [←headEq]
  exact .insert s.epoch e p _ _ cs fresh (raw.trans (congrArg some eq)) lines lace

structure Erasure (s : Frame hs A j) (i : Address) (c : Cell (epochHeight j)) where
  after : Frame hs A j
  data : Removed rep (epochHeight j)
  returned : (s.store.remove hs (rankBudget j) s.epoch.valid.2.2 i).ret=some data
  updated : data.store=after.store
  count : after.epoch.count=s.epoch.count
  ranks : after.epoch.head.ranks=s.epoch.head.ranks
  blocks : ∀ k, (after.epoch.head.blocks.get k).lines=
    if k=c.slot then (s.epoch.head.blocks.get c.slot).lines.erase c.line else (s.epoch.head.blocks.get k).lines
  slot : data.primary.slot=c.slot
  line : data.primary.point=c.line
  geometry : after.epoch.lines=s.epoch.lines.erase c.line
  hit : data.primary.hit=true ↔ c.line ∈ UpperChain (s.epoch.head.blocks.get c.slot).lines
  exposed : data.primary.exposed=JoinDelete.newlyVisible (s.epoch.head.blocks.get c.slot).lines
    ((s.epoch.head.blocks.get c.slot).lines.erase c.line)
  call : Call hs A j s.epoch [.erase (s.epoch.head.blocks.get c.slot).lines c.line] [] 1
    (s.epoch.head.erase hs s.epoch.valid.2.2 i).time after.epoch
  work : (s.store.remove hs (rankBudget j) s.epoch.valid.2.2 i).time+after.timeBank ≤ s.timeBank+eraseFee hs A j
  issued : data.issues*rankBudget j+after.chunkBank ≤ s.chunkBank+7*rankBudget j

def erase (s : Frame hs A j) (i : Address) (c : Cell (epochHeight j)) (lookup : s.epoch.head.directory.cells i=some c)
    (live : c.live=true) (large : 256≤j) (mon : Monotone D) : Erasure s i c := Classical.choice <| by
  obtain ⟨v,z,done,head,good,lines,known,hit,exposed,identity,ranks,fields,issues,paid⟩ :=
    remove_budget hs s.epoch.shadow s.chunks s.fresh s.valid s.epoch.count s.epoch.valid mon i c lookup live large s.epoch.capacity
  let e : Epoch hs A j := ⟨v,s.epoch.count,good,s.epoch.capacity⟩
  have storeEq : z.store=⟨e.head,z.store.chunks,z.store.fresh⟩ := by
    change z.store=⟨Head.project v,z.store.chunks,z.store.fresh⟩; rw [←head]
  let after : Frame hs A j := ⟨e,z.store.chunks,z.store.fresh,storeEq ▸ known⟩
  have origin := (remove_origin hs s.store (rankBudget j) s.epoch.valid.2.2 i z done).1
  exact ⟨⟨after,z,done,storeEq,rfl,ranks,fields,congrArg Deletion.slot identity,congrArg Deletion.point identity,lines,hit,exposed,
    .erase s.epoch e c i lookup live _ _ (origin.trans (congrArg some identity)) lines ranks fields,by
      change _+credit (primary hs) v ≤ credit (primary hs) s.epoch.shadow+(_+_)
      rw [←Nat.add_assoc]; exact paid,issues⟩⟩

end Frame
end DCH.Parametric.Outer.Catalog
