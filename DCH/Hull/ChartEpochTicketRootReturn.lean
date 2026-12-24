module

public import DCH.Hull.ChartEpochTicketBottom
public import DCH.Hull.ChartSlotGroveIndexWeighed
public import DCH.Hull.ChartSlotGrovePeerResult
public import DCH.Hull.ChartSlotGrovePeerLeaf
import Mathlib.Tactic

/-! Dispatch the complete packed return on the actual registers of the point registry and retain its outer frame. -/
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

open Grove.Upward
open JoinDelete.ReplyPath (remaining)

def Deep (a : State hs hp j) (p : Point) (live : p∈a.data.live) :=
  1<(Owner.removedLines a p live).card ∨
    ¬Owner.rankZero a p live ∧ 1<(a.data.frame.epoch.head.blocks.get (Slot.target a p live)).weight

def RootCall (hs : Merger.Spec ops rep φ C) (p : Point) (out : Outer.Block rep) (s t : Desk)
    (n : ℕ) (xs : List (Finset Point)) (time : ℕ) (dir : JoinDelete.Physical.Directory) (x : Rows 6)
    (H : Rows 9) (mate : ℕ→ℕ) (z inner : Rows 6) :=
  let S := out.lines
  ∃node,∃cell : Merger.Physical.Cell,∃L k next,
    s.reg 1=.ptr node ∧ s.reg 2=.ptr cell.addr ∧ cell.point=p ∧ cell.base=dir.base p ∧
    Grove.Trail hs x.keys dir p H node cell (n+1) S ∧
    Descent.Ready t L next k inner ∧ Kept H z mate L k next ∧ Lift.Closed L ∧
    Shipment hs x.keys dir p H node cell S n s t L xs time ∧
    (Grove.Prepare.Operand.Index.TerminalClosure hs x.keys dir p →
      ∃Y,Grove.Family hs x.keys ∅ dir L ((BlockState.primary hs).erase out p).ret node Y)

def Bank.ReturnedRoot (Y : Bank W) (a : State hs hp j) (p : Point) (big : 256≤j)
    (live : p∈a.data.live) (s t : Memory K 6) (frame : Rows 6) (c : Config) (f : Fleet)
    (scope : Option (Finset ℕ)) (A : ArchiveRows) (n : ℕ) (xs : List (Finset Point)) (time : ℕ) :=
  Y.Opened a p big live s frame c f scope A
    (RootCall hs p (a.data.frame.epoch.head.blocks.get (Slot.target a p live)) (desk (Y.gather s)) (desk (Y.gather t)) n xs time) ∧
  (Y.gather t).reg 37=(Y.gather s).reg 37 ∧
  (∀i,(∀l,Y.saved l≠i) → t.extra i=s.extra i)

set_option maxRecDepth 4096 in
theorem Bank.Opened.returned_root (start : Y.Opened a p big live s frame c f scope A)
    (many : Deep a p live) :
    let S := Owner.removedLines a p live
    ∃t n xs time,(Y.callDesk roundPacket).Runs s t time (s.size+14*Grove.Upward.reports p xs+2*(Grove.packet S p).length) ∧
      Y.LocalRun roundPacket s t time (s.size+14*Grove.Upward.reports p xs+2*(Grove.packet S p).length) ∧
      Y.ReturnedRoot a p big live s t frame c f scope A n xs time ∧ 2^(n+1)≤a.data.count ∧
      xs.length=n+1 ∧ (∀U∈xs,p∈UpperChain U ∧ U⊆S) ∧
      time+7000*remaining p xs+13944*(Grove.packet S p).length ≤ prepaid S xs+296 := by
  obtain ⟨v,addr,td,dir,table,ids,x,w,H,mate,r,book,g,k,u,inner,z,entry,moved,heap,away,
    safe,fleet,num,before,off,remote,names,ready,_⟩ := start
  obtain ⟨node,cell,n,head,occ,pt,base,path,⟨X,tree,hx⟩,_,pos⟩ := (ready.path.traced ready.keptImage).trace
  have depth : 2^n≤a.data.count := by
    rw [←(Grove.Prepare.Operand.Index.weigh tree hx pt path).weight]
    let F := a.data.frame
    exact Kinetic.weight_le_history (BlockState.primary hs) F.epoch.shadow.layer F.epoch.valid.1 _ _
      F.epoch.valid.2.1 (Slot.target a p live)
  have nonempty : 0<n := by
    rcases many with large|⟨_,weight⟩
    · exact pos large
    apply Nat.pos_of_ne_zero
    rintro rfl
    have unit := (Grove.Prepare.leaf_shape tree hx path.path).unit
    rw [unit] at weight
    exact Nat.lt_irrefl _ weight
  cases n with
  | zero => exact (Nat.lt_irrefl _ nonempty).elim
  | succ n =>
    obtain ⟨_,_,oc⟩ := ready.ready.ranks
    have ok : Descent.Ready (desk (Y.gather s)) H mate z (book ∪ inner) :=
      ⟨ready.split,ready.apart,oc.start.data.heap,ready.ready.ranks.release⟩
    obtain ⟨b,l,L,next,xs,time,run,done_,kept,alive,res,restored⟩ :=
      packet_tree tree hx pt path ok oc.start.ready.1 ready.path.entered.base occ
    obtain ⟨t,full,inline,same,count,preserved⟩ := Y.callDesk_runs roundPacket s run
    refine ⟨t,n,xs,time,full,inline,⟨⟨v,addr,td,dir,table,ids,x,w,H,mate,r,book,g,k,u,inner,z,
      entry,moved,heap,away,safe,fleet,num,before,off,remote,names,ready,?_⟩,count,preserved⟩,depth,res.bound⟩
    rw [same]
    exact ⟨node,cell,L,l,next,head,occ,pt,base,path,done_,kept,alive,res,restored⟩

def Bank.toRoot (Y : Bank W) : Routine (9+K) 6 :=
  .seq (port 0) (handoff W.erase (Y.branchWith Owner.routeTree)) (Y.callDesk roundPacket)

set_option maxRecDepth 4096 in
theorem Bank.Staged.toRoot (big : 256≤j) (live : p∈a.data.live)
    (prior : Y.Staged a ⟨s.extra,h⟩ c f scope A (BlockImage.satisfies (Grove.Cover a)))
    (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame) (arg : Argument s p)
    (seen : Visible a p live) (many : Deep a p live) :
    let S := Owner.removedLines a p live
    let l := (Owner.Solo.prior a p live).length
    ∃t r n xs time,
      Y.toRoot.Runs s t (Epoch.Registry.rate*(j+1)+8*j+35*l+106+time)
        (s.size+l+14*Grove.Upward.reports p xs+2*(Grove.packet S p).length) ∧
      (Y.ContinueRoute s r (Epoch.Registry.rate*(j+1)+8*j+35*l+105) (s.size+l) ∧
        r.size≤s.size+l ∧ Y.LocalRun roundPacket r t time
          (r.size+14*Grove.Upward.reports p xs+2*(Grove.packet S p).length)) ∧
      Y.ReturnedRoot a p big live r t frame c f scope A n xs time ∧ 2^(n+1)≤a.data.count ∧
      (∀i,(∀d,Y.saved d≠i) → W.Outside i → i≠W.header.live → i≠W.header.points →
        i≠W.header.arena → t.extra i=s.extra i) ∧
      (∀i∈c.area f,r.heap.lookup i=h.lookup i) ∧
      xs.length=n+1 ∧ (∀U∈xs,p∈UpperChain U ∧ U⊆S) ∧
      time+7000*remaining p xs+13944*(Grove.packet S p).length ≤ prepaid S xs+296 := by
  have bottom : ¬Owner.rankZero a p live := by
    rcases many with many|high
    · intro low
      rw [Owner.removedLines,Owner.leaf_lines a p live low,Finset.card_singleton] at many
      exact Nat.lt_irrefl _ many
    exact high.1
  obtain ⟨r,start,more,saved,stable,opened⟩ := prior.begin_tree_area big live eq dis arg seen bottom
  obtain ⟨t,n,ys,time,call,inline,done_,height,costs⟩ := opened.returned_root many
  have full := Routine.seq_runs (port 0) start call
  have size := start.output_size
  exact ⟨t,r,n,ys,time,full.mono (by omega) (by omega),⟨more,size,inline⟩,done_,height,
    fun i hi ho hl hp ha => (done_.2.2 i hi).trans (saved i hi ho hl hp ha),stable,costs⟩

theorem Bank.ReturnedRoot.output {n time : ℕ} {ys : List (Finset Point)}
    (ret : Y.ReturnedRoot a p big live s t frame c f scope A n ys time) :
    let b := desk (Y.gather t)
    ∃dir node L k next inner,Descent.Ready b L next k inner ∧ Lift.Closed L ∧
      Grove.Window dir p (Owner.removedLines a p live) node (Grove.Upward.output b L) ∧
      b.reg 8=.nil ∧ Grove.Hands (desk (Y.gather s)) b ∧
      (∀q∈Owner.removedLines a p live,readable dir L q) ∧
      ∃before,Merger.Physical.Extends before L ∧
        Grove.Upward.External dir before L (Grove.packet (Owner.removedLines a p live) p) (b.reg 2) := by
  obtain ⟨_,_,_,dir,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
    _,node,cell,L,k,next,_,_,_,_,trail,ok,_,alive,path,_⟩ := ret.1
  exact ⟨dir,node,L,k,next,_,ok,alive,path.output,path.clear,path.saved,
    fun _ h => (path.locators trail h).2,path.report⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
