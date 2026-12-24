module

public import DCH.Hull.ChartEpochTicketRoute
public import DCH.Hull.ChartEpochTicketOpen
public import DCH.Hull.ChartSlotGroveBottomRegistered
import Mathlib.Tactic

/-! Keep a covered block image with the ticket movement and through the rank-zero journal return. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {scope : Option (Finset ℕ)}

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}

open Slot.Primary.Lift
open Buckets (Config)
open Buckets.Lines (Bench)
variable {W : Epoch.Registry.Wiring K} {a : State hs hp j} {cr : ℕ}
  {s t : Memory K 6} {h frame : Rows 6} {p : Point}


variable {Z : Bank P.wiring} {m : Store K 6}


open Buckets.Lines (Outside Contacts)
open Epoch.Group
variable {full : Bench} {after : Rows 6}


open Slot.Primary.Grove (Cover)

variable {Y : Bank W} {c : Config} {f : Buckets.Fleet}


def Retiring (a : State hs hp j) (p : Point) (big : 256≤j) (live : p∈a.data.live)
    (keep fresh : BlockImage j → Prop) :=
  ∀im,keep im → ∃past,Slot.Primary.Grove.ArchivedForest a past im.dir im.table im.header im.blocks ∧
    ∀k z M next,Kept im.blocks im.rows im.mate M z next →
      Slot.Primary.Grove.ArchivedForest (a.erase p big live).ret (Owner.retireArchive a past p big live)
        im.dir im.table k M →
      fresh ⟨im.dir,im.table,im.ids,k,z,M,next,im.book,im.owner⟩

variable {keep fresh : BlockImage j → Prop}

structure Passed.Covered (Y : Bank W) (a : State hs hp j) (p : Point) (t : Memory K 6)
    (h frame : Rows 6) (c : Config) (f : Buckets.Fleet) (scope : Option (Finset ℕ) := none)
    (guarded : ArchiveRows) (keep : BlockImage j → Prop) : Prop where
  heap : t.heap=h ∪ frame
  disjoint : h.Disjoint frame
  history : ∃s own u,s.heap=own ∪ frame ∧ own.Disjoint frame ∧
    Y.Staged a ⟨s.extra,own⟩ c f scope guarded keep ∧ Argument s p ∧
    W.erase.Runs s u (Epoch.Registry.rate*(j+1)) (s.size+3) ∧
    W.Preserved s u ∧ t.heap=u.heap ∧ t.extra=u.extra

theorem Passed.covered_ranks {A : ArchiveRows} (big : 256≤j) (live : p∈a.data.live)
    (ok : Passed.Covered Y a p t h frame c f scope A keep) :
    let b := (a.erase p big live).ret
    let u := Y.gather (loaded W t)
    ∃v addr td dir table ids x w H mate r book g i,
      W.Entry b v addr td b.book ⟨t.extra,h⟩ scope ∧ i∈td.ids ∧ td.coord i=p ∧
      Holds c a dir table ids u x w H mate r book g td v.live ∧
      Outside c h w book td v.live ∧
      Protected A h c f w book H mate td v.live r ∧
      Residents (hp:=hp) c f a.data.idx h w book td v.live ∧ u.reg 38=.ptr i ∧
      keep ⟨dir,table,ids,x,w,H,mate,book,g⟩ := by
  obtain ⟨s,own,u,union,apart,entry,arg,go,preserved,heap,regs⟩ := ok.history
  obtain ⟨v,addr,td,dir,table,ids,x,w,H,mate,r,book,g,start,old,keep_,fleet,trees⟩ := entry
  obtain ⟨k,z,i,eq,dis,post,ext,ptr,mem,coord⟩ :=
    W.erase_ticket s union apart start p big live arg go
  have same : h=k := (Finmap.union_cancel ok.disjoint dis).mp (ok.heap.symm.trans (heap.trans eq))
  subst k
  have keep : W.Preserved s (loaded W t) := by
    intro l out count points arena
    rw [extra_loaded,regs];exact preserved l out count points arena
  have moved := old.move (Y.retain keep own) ok.heap ext
  refine ⟨z,addr,td,dir,table,ids,x,w,H,mate,r,book,g,i,?_,mem,coord,moved,
    (old.separate.survive ext).1,keep_.uptake ext,fleet.uptake ext,?_,trees⟩
  · rw [regs];exact post
  · change (loaded W t).reg (port 4)=.ptr i
    simp only [loaded,Store.put,Function.update_self,regs,ptr]

set_option maxRecDepth 4096 in
theorem Passed.bottom_runs {A : ArchiveRows} (big : 256≤j) (live : p∈a.data.live)
    (miss alt : Routine 37 6) (rule : Retiring a p big live keep fresh) (bottom : Owner.rankZero a p live)
    (ok : Passed.Covered Y a p t h frame c f scope A keep) :
    let b := (a.erase p big live).ret
    let plan := emitErase a p big live
    ∃r after,(Y.branchCases miss alt).Runs t r (8*j+149) (t.size+5) ∧ r.heap=after ∪ frame ∧ after.Disjoint frame ∧
      (∀i,(∀l,Y.saved l≠i) → r.extra i=t.extra i) ∧
      Registered Y b a.data.idx plan.journal.ret ⟨r.extra,after⟩ c f A fresh ∧
      (∀i∈c.area f,after.lookup i=h.lookup i) := by
  obtain ⟨v,addr,td,dir,table,ids,x,w,H,mate,fb,book,g,i,post,hit,coord,old,safe,kept,fleet,input,trees⟩ :=
    Passed.covered_ranks big live ok
  obtain ⟨past,forest,retained⟩ := rule _ trees
  let u := Y.gather (loaded W t)
  obtain ⟨full,row,k,z,M,next,inner_,run,num,priorCut,lay,heap,_,dis,eq,apart,spare,queue,pins,cover⟩ :=
    registeredBottom_runs a p big live miss alt old post.indexed.unique hit coord input bottom forest
  have go := (Y.branchCases_runs (t:=t) miss alt run).mono (show _≤8*j+149 by omega)
    (max_le (Nat.le_add_right ..) (le_refl (t.size+5)))
  obtain ⟨after,cut,contacts,stable⟩ := safe.delete (h:=u.heap) ok.heap ok.disjoint
    (area post) hit old.contacts heap eq apart
  have update := old.ranks.prune (y:=(a.erase p big live).ret) priorCut rfl num lay heap dis eq apart pins
  obtain ⟨trim,separate⟩ := update.trim (Y.save_retained t full after) cut
  obtain ⟨now,stable_⟩ := fleet.retire ok.heap ok.disjoint heap eq apart cut.split
  have protected_ := kept.retire ok.heap ok.disjoint heap eq apart cut.split ⟨spare.spare⟩
  rw [priorCut] at protected_
  have track := Y.track post stable (level_of_layout lay)
  refine ⟨_,after,go,cut.split,cut.apart,fun i hi => Y.save_kept i hi,
    ⟨now.joint,now.align,now.valid,now.distinct,v,addr,td,dir,table,ids,k,z,M,next,
      row,book,g,track,trim,separate,contacts,now.away,protected_,retained _ _ _ _ spare cover,?_⟩,stable_⟩
  change ReadyQueue _ _ _ ((Y.save t full).extra (Y.saved 19)) _
  rw [Y.save_private _ (by decide) (by decide) (by decide)]
  exact queue

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
