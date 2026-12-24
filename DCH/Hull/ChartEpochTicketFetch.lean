module

public import DCH.Hull.ChartEpochTicketCursor
import Mathlib.Tactic

/-! Execute the actual journal fetch. The command and remaining queue refer to the same rank rows, and the ports contain the arguments of the selected symbolic call. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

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

def Bank.Fetched (Y : Bank W) (a : State hs hp j) (links : Buckets.Lines.Links)
    (cmd : SCall) (cs : List SCall) (s : Memory K 6) (own : Rows 6) (i : ℕ) (r : Driver.Row) :=
  s.reg (port 3)=r 2 ∧ s.reg (port 4)=r 3 ∧ s.reg (port 5)=.ptr i ∧
  ∃v addr td c dir table ids x w H mate fb book g,
    Tracked W a v addr td ⟨s.extra,own⟩ ∧
    WithLinks c a dir table ids (Y.view ⟨s.extra,own⟩) x w H mate (some fb) book g links ∧
    Outside c own w book td v.live ∧ Contacts a.book own g td ∧
    w.lookup i=some r ∧ CommandArgs c w fb r cmd ∧ ReadyQueue c w fb (s.extra (Y.saved 19)) cs

theorem Bank.Pending.fetch (pending : Y.Pending a links (cmd::cs) ⟨s.extra,h⟩)
    (eq : s.heap=h ∪ frame) (cursor : G.cursor=Y.saved 19) :
    ∃i r,s.extra G.cursor=.ptr i ∧ h.lookup i=some r ∧ decide (r 1=.nil)=Driver.kind cmd ∧
      (G.fetch.code (port 0)).Runs s (G.loaded s i r) 12 s.size ∧
      Y.Fetched a links cmd cs (G.loaded s i r) h i r := by
  obtain ⟨v,addr,td,c,dir,table,ids,x,w,H,mate,fb,book,g,tracked,lay,off,contacts,
    i,r,ptr,read,kind,tail⟩ := pending
  have at_ : s.extra G.cursor=.ptr i := cursor ▸ ptr
  have rd : h.lookup i=some r := lay.read _ _ read
  have first := G.fetch_runs s at_ (by
    rw [eq,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd),rd])
  obtain ⟨_,regs,_,_,_,left,right,handle⟩ := G.loaded_ports s i r
  refine ⟨i,r,at_,rd,?_,first,left,right,handle,v,addr,td,c,dir,table,ids,x,w,H,mate,fb,
    book,g,?_,?_,off,contacts,read,kind,?_⟩
  · cases cmd with
    | publish => simp [kind.1,Driver.kind]
    | erase => simp [kind.1,Driver.kind]
  · rw [regs,cursor];exact tracked.shift Y (r 0)
  · rw [regs,cursor];exact Y.keep_layout lay (r 0)
  · rw [regs,cursor,Function.update_self];exact tail

theorem Bank.Fetched.tail {i r} (f : Y.Fetched a links cmd cs s h i r) :
    Y.Pending a links cs ⟨s.extra,h⟩ := by
  obtain ⟨_,_,_,v,addr,td,c,dir,table,ids,x,w,H,mate,fb,book,g,tracked,lay,off,
    contacts,_,_,tail⟩ := f
  exact ⟨v,addr,td,c,dir,table,ids,x,w,H,mate,fb,book,g,tracked,lay,off,contacts,tail⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
