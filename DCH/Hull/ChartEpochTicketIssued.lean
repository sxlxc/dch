module

public import DCH.Hull.ChartEpochTicketFleet
import Mathlib.Tactic

/-! The point registry supplies a specific ticket and transfers the resident index together with the primary representation. -/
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


variable {cmd : SCall} {cs : List SCall} {links : Buckets.Lines.Links}
  {G : Driver K} {Y : Bank W} {idx : IndexState hp}

open Buckets (Fleet)
open IntervalTree.BucketMemory.Native (Joint Aligned Transition roomPeak roomCost)
open IntervalTree.BucketMemory (Valid Distinct)
variable {c : Config} {i l : ℕ} {f g : Fleet} {k : Rows 6} {r : Driver.Row}

variable {S : Scratch Y} {v : Roster.Image a} {addr : Address → ℕ} {td : TicketTree.Directory}

structure Issued (Y : Bank W) (a : State hs hp j) (p : Point)
    (t : Memory K 6) (h frame : Rows 6) (c : Config) (f : Fleet) (scope : Option (Finset ℕ) := none)
    (A : ArchiveRows := {}) (prior : Shape j := anyShape j) : Prop where
  heap : t.heap=h ∪ frame
  disjoint : h.Disjoint frame
  row : Located p t h
  history : ∃s own u,s.heap=own ∪ frame ∧ own.Disjoint frame ∧
    Y.Staged a ⟨s.extra,own⟩ c f scope A (BlockImage.satisfies prior) ∧ Argument s p ∧
    W.add.Runs s u (Epoch.Registry.rate*(j+1)) (s.size+3) ∧
    W.Preserved s u ∧ ((recover K).code (port 0)).Runs u t 6 u.size ∧
    t.heap=u.heap ∧ t.extra=u.extra

theorem Delivered.issued (big room fresh) (ok : P.Delivered X mono P.wiring.add
    a (a.add p big room fresh).ret p cr t h frame)
    (ready : ∀m,P.Current X mono a cr m → ∃c f,Z.Equipped a m c f ∧ c.assets f≤cr) :
    ∃c f,Issued Z a p t h frame c f ∧ c.assets f≤cr := by
  obtain ⟨s,own,u,union,apart,entry,arg,go,preserved,read,heap,regs,_⟩ := ok.history
  obtain ⟨c,f,prior,budget⟩ := ready _ entry
  exact ⟨c,f,⟨ok.heap,ok.disjoint,ok.row,s,own,u,union,apart,prior.staged,arg,go,preserved,read,heap,regs⟩,
    budget⟩

theorem Issued.ranks {A : ArchiveRows} {prior : Shape j} (big room fresh) (ok : Issued Y a p t h frame c f scope A prior) :
    let b := (a.add p big room fresh).ret
    ∃v addr td dir table ids x w H mate r book g i,
      W.Entry b v addr td b.book ⟨t.extra,h⟩ scope ∧ i∈td.ids ∧ td.coord i=p ∧
      Holds c a dir table ids (Y.gather t) x w H mate r book g td v.live ∧
      Outside c h w book td v.live ∧
      Residents (hp:=hp) c f a.data.idx h w book td v.live ∧
      Protected A h c f w book H mate td v.live r ∧
      prior dir table x H ∧ Ticket c a.book (Y.gather t) w book p i := by
  obtain ⟨s,own,u,union,apart,entry,arg,go,preserved,read_,heap,regs⟩ := ok.history
  obtain ⟨v,addr,d,dir,table,ids,x,w,H,mate,fb,book,g,start,old,guarded,fleet,marked⟩ := entry
  obtain ⟨k,z,idx,e,i,row,l,ticket,eq,dis,post,ext,ptr,rd,link,hit,coord,read,ex⟩ :=
    W.add_ticket s union apart start p big room fresh arg go
  have same : h=k := (Finmap.union_cancel ok.disjoint dis).mp
    (ok.heap.symm.trans (heap.trans eq))
  subst k
  have held : W.Preserved s t := by
    intro i out live points arena
    rw [regs];exact preserved i out live points arena
  have moved := old.move (Y.retain held own) ok.heap ext
  have look : t.heap.lookup l=some ticket := by
    rw [ok.heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some read),read]
  have found : u.heap.lookup i=some row := by
    rw [eq,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd),rd]
  let b := ((u.put (port 1) (row 0)).put (port 2) (row 1)).put (port 4) (row 4)
  have ev : (recover K).exec u=some b := by
    simp [recover,Merger.Physical.BridgeCode.ops,Merger.Physical.BridgeCode.Script.exec,
      Merger.Physical.BridgeCode.Atom.exec,Store.put,port_diff,ptr,found,b]
  have done_ : t=b := Epoch.Registry.same_output read_ (((recover K).sound (port 0) ev).1)
  refine ⟨z,idx,e,dir,table,ids,x,w,H,mate,fb,book,g,l,?_,hit,coord,moved,
    (old.separate.survive ext).1,fleet.uptake ext,guarded.uptake ext,marked,?_⟩
  · rw [regs];exact post
  exact moved.ticket (p:=p) post.indexed.unique hit coord (by rw [done_];exact link)
    ⟨ticket,look,ex⟩ ok.row.argument.1 ok.row.argument.2

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
