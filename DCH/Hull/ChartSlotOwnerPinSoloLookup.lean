module

public import DCH.Hull.ChartSlotOwnerPinSoloBranch
public import DCH.Hull.ChartEpochTicketHidden
import Mathlib.Tactic

/-! From a roster and a paired join, physically look up the ticket, splice out its roster row, update the join and issue both journal commands. -/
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

open Buckets.Lines (Restored SeparateAt Returned Intact)
open BucketMemory.Native.Historical (Preserves)
variable {td : TicketTree.Directory} {xs : List ℕ}
  {w book z newBook outer inner : Rows 6}
  {H M : Rows 9} {mate next : ℕ→ℕ} {fb : Option FallbackRow} {A : ArchiveRows}
open JoinDelete (inputsAt)
variable {dir : JoinDelete.Physical.Directory} {table : Slot.Table (epochHeight j)}
  {ids : List ℕ} {x : Rows 6} {name : Point → ℕ} {J T₀ : Rows 9}
  {S T : Finset Point} {side : Bool} {left right : List Merger.Physical.Cell}
  {l₀ r₀ child leaf root : ℕ} {fork : Slot.Primary.Wire.Mounted J H dir S T left right l₀ r₀ child leaf root}

/-- The selected rank was built from two children, one of which consists of the
deleted point. We keep the join witness tied to these exact rank and owner rows. -/
def Bank.SoloStored (Y : Bank W) (a : State hs hp j) (m : Store K 6) (c : Config)
    (f : Fleet) (p : Point) (live : p∈a.data.live) (S T : Finset Point) (side : Bool)
    (scope : Option (Finset ℕ) := none) (guarded : ArchiveRows := {}) :=
  ∃v addr td dir table ids x w H mate r book g,
    W.Entry a v addr td a.book m scope ∧
    Holds c a dir table ids (Y.view m) x w H mate r book g td v.live ∧
    Protected guarded m.heap c f w book H mate td v.live r ∧
    Residents (hp:=hp) c f a.data.idx m.heap w book td v.live ∧
    ∃J left right l₀ r₀ child leaf root T₀,
    ∃fork : Slot.Primary.Wire.Mounted J H dir S T left right l₀ r₀ child leaf root,
    ∃issued : Owner.Solo.At a p live table x fork side, Owner.Solo.Context issued T₀

theorem Bank.SoloStored.equipped {live} (old : Y.SoloStored a m c f p live S T side scope A) :
    Y.Equipped a m c f scope A := by
  obtain ⟨v,addr,td,dir,table,ids,x,w,H,mate,r,book,g,entry,old,protected_,residents,_⟩ := old
  exact ⟨v,addr,td,dir,table,ids,x,w,H,mate,r,book,g,entry,old,protected_,residents⟩

set_option maxRecDepth 4096 in
theorem Bank.SoloStored.erase_prefix (big : 256≤j) (live : p∈a.data.live)
    (prior : Y.SoloStored a ⟨s.extra,h⟩ c f p live S T side scope A)
    (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame) (arg : Argument s p)
    (seen : Visible a p live) (bottom : ¬Owner.rankZero a p live)
    (small : Owner.Solo.Short a p live) :
    let b := (a.erase p big live).ret
    let plan := emitErase a p big live
    let I := inputsAt false S T
    let I' := I.replace side p []
    ∃r after n, (handoff W.erase Y.solo).Runs s r n (s.size+12*j+13*(I.report I').length+26) ∧
      n+Owner.Solo.credit I' ≤ Owner.Solo.credit I+Epoch.Registry.rate*(j+1)+504*j+3240 ∧
      r.heap=after ∪ frame ∧ after.Disjoint frame ∧
      (∀i,(∀l,Y.saved l≠i) → W.Outside i → i≠W.header.live → i≠W.header.points →
        i≠W.header.arena → r.extra i=s.extra i) ∧
      Buffered Y b a.data.idx plan.journal.ret ⟨r.extra,after⟩ c f A ∧
      (∀i∈c.area f,after.lookup i=h.lookup i) := by
  obtain ⟨v,addr,td,dir,table,ids,x,w,H,mate,r,book,g,start,old,keep_,fleet,J,left,right,l₀,r₀,
    child,leaf,root,T₀,fork,issued,fr⟩ := prior
  obtain ⟨t,k,run,heap,away,_,pres,_,_,output⟩ := W.erase_detail s eq dis start p big live arg
  obtain ⟨q,read_,same,regs,_⟩ := recover_runs t heap output
  obtain ⟨l,z,i,eq',dis',entry,ext,ptr,mem,coord⟩ :=
    W.erase_ticket s eq dis start p big live arg run
  have same_ : k=l := (Finmap.union_cancel away dis').mp (heap.symm.trans eq')
  subst l
  have held : W.Preserved s (loaded W q) := by
    intro l out count points arena
    rw [extra_loaded,regs];exact pres l out count points arena
  have moved := old.move (Y.retain held h) (same.trans heap) ext
  have input : (Y.gather (loaded W q)).reg 38=.ptr i := by
    change (loaded W q).reg (port 4)=.ptr i
    simp only [loaded,Store.put,Function.update_self,regs,ptr]
  rw [←regs] at entry
  obtain ⟨u,after,n,go,budget,stored,sep,keep,post,kept⟩ :=
    Y.solo_runs big live (same.trans heap) away entry mem coord moved
      (old.separate.survive ext).1 (keep_.uptake ext) (fleet.uptake ext) input seen bottom small issued fr
  have full := Routine.seq_runs (port 0) run (Routine.seq_runs (port 0) read_ go)
  have first := run.output_size
  have second := read_.output_size
  refine ⟨_,_,_,full.mono le_rfl ?_,?_,stored,sep,
    fun i off tree live points arena => (keep i off).trans (by rw [regs];exact pres i tree live points arena),
    post,?_⟩
  · clear * - first second
    omega
  · clear * - budget
    omega
  · intro i hi
    exact (kept i hi).trans (ext.outside i (fleet.joint.live hi)
      (fun hit => fleet.away i (.inr (.inr (.inl hit))) hi)
      (fun hit => fleet.away i (.inr (.inr (.inr hit))) hi)).1


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
