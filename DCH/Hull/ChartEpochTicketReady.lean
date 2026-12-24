module

public import DCH.Hull.ChartEpochTicketWiring
import Mathlib.Tactic

/-! From the controller handoff, recover the precise input for the primary insertion. The previous rank state determines the registry witnesses used in the proof. -/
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


def Bank.Mounted (Z : Bank W) (a : State hs hp j) (m : Store K 6)
    (v : Roster.Image a) (_ : Address → ℕ) (d : TicketTree.Directory) : Prop :=
  ∃c dir table ids x w H mate r book g,
    Holds c a dir table ids (Z.view m) x w H mate r book g d v.live

def Bank.Ready (Z : Bank W) (a : State hs hp j) (m : Store K 6) (scope : Option (Finset ℕ) := none) : Prop :=
  ∃v addr d,W.Entry a v addr d a.book m scope ∧ Z.Mounted a m v addr d

theorem Delivered.ranks (big room fresh) (ok : P.Delivered X mono P.wiring.add
    a (a.add p big room fresh).ret p cr t h frame)
    (ready : ∀m,P.Current X mono a cr m → Z.Ready a m) :
    let b := (a.add p big room fresh).ret
    ∃v addr td c dir table ids x w H mate r book g i,
      P.wiring.Entry b v addr td b.book ⟨t.extra,h⟩ ∧ i∈td.ids ∧ td.coord i=p ∧
      Holds c a dir table ids (Z.gather t) x w H mate r book g td v.live ∧
      Buckets.Lines.Outside c h w book td v.live ∧
      Ticket c a.book (Z.gather t) w book p i := by
  obtain ⟨s,own,_,_,_,v,addr,td,i,row,_,pres,_,prior,ext,post,ptr,hit,coord,read,power⟩ :=
    ok.add_history big room fresh (Z.Mounted a) ready
  obtain ⟨c,dir,table,ids,x,w,H,mate,r,book,g,old⟩ := prior
  have moved := old.move (Z.retain pres own) ok.heap ext
  have rd : t.heap.lookup i=some row := by
    rw [ok.heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some read),read]
  refine ⟨v,addr,td,c,dir,table,ids,x,w,H,mate,r,book,g,i,post,hit,coord,moved,(old.separate.survive ext).1,?_⟩
  exact moved.ticket (p:=p) post.indexed.unique hit coord ptr ⟨row,rd,power⟩
    ok.row.argument.1 ok.row.argument.2

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
