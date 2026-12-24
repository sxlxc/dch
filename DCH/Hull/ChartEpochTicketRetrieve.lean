module

public import DCH.Hull.ChartEpochTicketFleet
public import DCH.Hull.ChartTicketUnlink
import Mathlib.Tactic

/-! Recover the exact deletion ticket from the lookup register. This costs one copy and requires no second dictionary search. -/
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


open Merger.Physical.BridgeCode (Atom)

def fetch (W : Epoch.Registry.Wiring K) : Atom (9+K) 6 :=
  .assignment (.copy (slot (W.bank 5)) (port 4))

def loaded (W : Epoch.Registry.Wiring K) (t : Memory K 6) := t.put (port 4) (t.extra (W.bank 5))

theorem fetch_runs (W : Epoch.Registry.Wiring K) (t : Memory K 6) :
    (fetch W).code.Runs t (loaded W t) 1 t.size :=
  (Atom.sound (show (fetch W).exec t=some (loaded W t) from rfl)).1

theorem extra_loaded (W : Epoch.Registry.Wiring K) (t : Memory K 6) :
    (loaded W t).extra=t.extra := by
  funext i
  change (loaded W t).reg (slot i)=t.reg (slot i)
  simp [loaded,Store.put,Function.update_of_ne (slot_ne i 4)]


variable {Y : Bank W} {c : Config} {f : Buckets.Fleet}

structure Passed (Y : Bank W) (a : State hs hp j) (p : Point) (t : Memory K 6)
    (h frame : Rows 6) (c : Config) (f : Buckets.Fleet) (scope : Option (Finset ℕ) := none)
    (guarded : ArchiveRows := {}) : Prop where
  heap : t.heap=h ∪ frame
  disjoint : h.Disjoint frame
  history : ∃s own u,s.heap=own ∪ frame ∧ own.Disjoint frame ∧
    Y.Equipped a ⟨s.extra,own⟩ c f scope guarded ∧ Argument s p ∧
    W.erase.Runs s u (Epoch.Registry.rate*(j+1)) (s.size+3) ∧
    W.Preserved s u ∧ t.heap=u.heap ∧ t.extra=u.extra

theorem Delivered.passed (big live) (ok : P.Delivered X mono P.wiring.erase
    a (a.erase p big live).ret p cr t h frame)
    (ready : ∀m,P.Current X mono a cr m → ∃c f,Z.Equipped a m c f ∧ c.assets f≤cr) :
    ∃c f,Passed Z a p t h frame c f ∧ c.assets f≤cr := by
  obtain ⟨s,own,u,union,apart,entry,arg,go,preserved,_,heap,regs,_⟩ := ok.history
  obtain ⟨c,f,prior,budget⟩ := ready _ entry
  exact ⟨c,f,⟨ok.heap,ok.disjoint,s,own,u,union,apart,prior,arg,go,preserved,heap,regs⟩,budget⟩

theorem Passed.erase_ranks {A : ArchiveRows} (big : 256≤j) (live : p∈a.data.live)
    (ok : Passed Y a p t h frame c f scope A) :
    let b := (a.erase p big live).ret
    let u := Y.gather (loaded W t)
    ∃v addr td dir table ids x w H mate r book g i,
      W.Entry b v addr td b.book ⟨t.extra,h⟩ scope ∧ i∈td.ids ∧ td.coord i=p ∧
      Holds c a dir table ids u x w H mate r book g td v.live ∧
      Outside c h w book td v.live ∧
      Protected A h c f w book H mate td v.live r ∧
      Residents (hp:=hp) c f a.data.idx h w book td v.live ∧ u.reg 38=.ptr i := by
  obtain ⟨s,own,u,union,apart,entry,arg,go,preserved,heap,regs⟩ := ok.history
  obtain ⟨v,addr,td,dir,table,ids,x,w,H,mate,r,book,g,start,old,keep_,fleet⟩ := entry
  obtain ⟨k,z,i,eq,dis,post,ext,ptr,mem,coord⟩ :=
    W.erase_ticket s union apart start p big live arg go
  have same : h=k := (Finmap.union_cancel ok.disjoint dis).mp (ok.heap.symm.trans (heap.trans eq))
  subst k
  have keep : W.Preserved s (loaded W t) := by
    intro l out count points arena
    rw [extra_loaded,regs];exact preserved l out count points arena
  have moved := old.move (Y.retain keep own) ok.heap ext
  refine ⟨z,addr,td,dir,table,ids,x,w,H,mate,r,book,g,i,?_,mem,coord,moved,
    (old.separate.survive ext).1,keep_.uptake ext,fleet.uptake ext,?_⟩
  · rw [regs];exact post
  · change (loaded W t).reg (port 4)=.ptr i
    simp only [loaded,Store.put,Function.update_self,regs,ptr]

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
