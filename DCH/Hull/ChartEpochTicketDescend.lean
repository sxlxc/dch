module

public import DCH.Hull.ChartEpochTicketOpen
public import DCH.Hull.ChartSlotGroveStrike
import Mathlib.Tactic

/-! Lift the recursive join routine to the registers used by the ticket and journal controller. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}

variable {scope : Option (Finset ℕ)}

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

open Buckets.Lines (Restored SeparateAt Returned Intact)
open BucketMemory.Native.Historical (Preserves)
variable {td : TicketTree.Directory} {xs : List ℕ}
  {w book z newBook outer inner : Rows 6}
  {H M : Rows 9} {mate next : ℕ→ℕ} {fb : Option FallbackRow} {A : ArchiveRows}
open JoinDelete (inputsAt)
variable {dir : JoinDelete.Physical.Directory} {table : Slot.Table (epochHeight j)}
  {ids : List ℕ} {x : Rows 6} {name : Point → ℕ}

open Slot.Primary
open SingletonEdit.Join (potential)
variable {big : 256≤j} {live : p∈a.data.live}

def Bank.callDesk (Y : Bank W) (code : Routine 37 6) : Routine (9+K) 6 :=
  RegisterMap.program (code.bank 2) Y.route

/-- The exact local trace, together with its caller registers. This also
certifies an inlined call to the same program inside a branch. -/
structure Bank.LocalRun (Y : Bank W) (code : Routine 37 6) (s t : Memory K 6)
    (time peak : ℕ) : Prop where
  runs : code.Runs (desk (Y.gather s)) (desk (Y.gather t)) time peak
  result : Y.writeDesk s (desk (Y.gather t))=t

theorem Bank.callDesk_runs (Y : Bank W) (code : Routine 37 6) (s : Memory K 6)
    {out : Desk} {time peak : ℕ} (run : code.Runs (desk (Y.gather s)) out time peak) :
    ∃t,(Y.callDesk code).Runs s t time peak ∧ Y.LocalRun code s t time peak ∧ desk (Y.gather t)=out ∧
      (Y.gather t).reg 37=(Y.gather s).reg 37 ∧
      (∀i,(∀l,Y.saved l≠i) → t.extra i=s.extra i) := by
  let u := Y.gather s
  let full := out.extend (u.extra (R:=37) (K:=2))
  have call := code.bank_runs (u.extra (R:=37) (K:=2)) run
  unfold desk at call
  change (code.bank 2).Runs (u.base.extend (u.extra (R:=37) (K:=2))) full time peak at call
  rw [Store.extend_base] at call
  have final_ := RegisterMap.runs (code.bank 2) Y.route s.reg call
  unfold u Bank.gather at final_
  rw [RegisterMap.store_gather] at final_
  have same : Y.gather (Y.save s full)=full := RegisterMap.gather_store ..
  refine ⟨Y.save s full,final_,?_,?_,?_,fun i hi => Y.save_kept i hi⟩
  · have eq : desk (Y.gather (Y.save s full))=out := by rw [same];exact Store.base_extend _ _
    constructor <;> rw [eq]
    · exact run
    · rfl
  · rw [same];exact Store.base_extend _ _
  · rw [same]
    change full.reg (Fin.natAdd 37 (0 : Fin 2))=_
    simp only [full,Store.extend,Fin.addCases_right];rfl

/-- The two input states and the public report refer to the very same
physical calls that changed this packed heap. -/
def BottomCall (hs : Merger.Spec ops rep φ C) (p : Point) (S : Finset Point) (s t : Desk)
    (n : ℕ) (I J : Merger.Inputs) (dir : JoinDelete.Physical.Directory) (x : Rows 6)
    (H : Rows 9) (mate : ℕ→ℕ) (z inner : Rows 6) :=
  ∃node,∃cell : Merger.Physical.Cell,∃M L k next,∃e : Grove.Destination hs x.keys dir p M,
    s.reg 1=.ptr node ∧ s.reg 2=.ptr cell.addr ∧ cell.point=p ∧ cell.base=dir.base p ∧
    Grove.Trail hs x.keys dir p H node cell (n+1) S ∧
    Descent.Ready t L next k inner ∧ Kept H z mate L k next ∧ Lift.Closed L ∧
    Grove.Replaced hs x.keys dir p H node cell n s t L e S ∧ I=e.input ∧ J=e.output

def Bank.Bottom (Y : Bank W) (a : State hs hp j) (p : Point) (big : 256≤j)
    (live : p∈a.data.live) (s t : Memory K 6) (frame : Rows 6) (c : Config) (f : Fleet)
    (scope : Option (Finset ℕ)) (A : ArchiveRows) (n : ℕ) (I J : Merger.Inputs) :=
  Y.Opened a p big live s frame c f scope A
    (BottomCall hs p (Owner.removedLines a p live) (desk (Y.gather s)) (desk (Y.gather t)) n I J) ∧
  (Y.gather t).reg 37=(Y.gather s).reg 37 ∧
  (∀i,(∀l,Y.saved l≠i) → t.extra i=s.extra i)

set_option maxRecDepth 4096 in
theorem Bank.Opened.bottom (start : Y.Opened a p big live s frame c f scope A)
    (many : 1<(Owner.removedLines a p live).card) :
    ∃t n,∃I J : Merger.Inputs,
             let price := 45*n+1092*(I.report J).length+2053
             (Y.callDesk Grove.strike).Runs s t price (s.size+8*(I.report J).length) ∧
             Y.Bottom a p big live s t frame c f scope A n I J ∧ n+1<a.data.count ∧
             price+potential J=potential I+45*n+2053 := by
  obtain ⟨v,addr,td,dir,table,ids,x,w,H,mate,r,book,g,k,u,inner,z,entry,moved,heap,away,
    safe,fleet,num,before,off,remote,names,ready,_⟩ := start
  obtain ⟨node,cell,n,head,occ,pt,base,path,_,width,pos⟩ := (ready.path.traced ready.keptImage).trace
  have nonempty := pos many
  cases n with
  | zero => exact (Nat.lt_irrefl _ nonempty).elim
  | succ n =>
    obtain ⟨_,_,oc⟩ := ready.ready.ranks
    have ok : Descent.Ready (desk (Y.gather s)) H mate z (book ∪ inner) :=
      ⟨ready.split,ready.apart,oc.start.data.heap,ready.ready.ranks.release⟩
    obtain ⟨b,l,L,next,M,e,run,done_,kept,alive,res,budget⟩ :=
      Grove.strike_runs path ok oc.start.ready.1 ready.path.entered.base occ
    obtain ⟨t,full,_,same,count,preserved⟩ := Y.callDesk_runs Grove.strike s run
    refine ⟨t,n,e.input,e.output,full,⟨⟨v,addr,td,dir,table,ids,x,w,H,mate,r,book,g,k,u,inner,z,
      entry,moved,heap,away,safe,fleet,num,before,off,remote,names,ready,?_⟩,count,preserved⟩,width,budget⟩
    rw [same]
    exact ⟨node,cell,M,L,l,next,e,head,occ,pt,base,path,done_,kept,alive,res,rfl,rfl⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
