module

public import DCH.Hull.ChartSlotPublishStatic
public import DCH.Hull.ChartGroupNativeCharges
import Mathlib.Tactic

/-! One primary insertion from the tagged point to an ordered heap list of publication commands. Both the rank handles and the cuts survive the call. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Outer (Block)
open Kinetic.Tournament
open Arena (front)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {d : JoinDelete.Physical.Directory}
  {m w frame : Rows 6} {h j a : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}
  {H : Rows 9} {mate : ℕ → ℕ} {events : List (Outer.Birth rep)} {js : List ℕ}
  {out : Block rep}


open Outer Catalog
variable {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D} {db : Slot.Table (epochHeight j)}

open Buckets (Config)
variable {c : Config}

open IntervalTree.BucketMemory.Native.Historical (Preserves)
open IntervalTree.Sentinels.Symbolic.RecordKeys (Row)
open Merger.Physical.BridgeCode (Script Atom ops assign)
variable {k z : Rows 6} {p : Point} {v : Tagged hs hp j}
  {fb : IntervalTree.Sentinels.Symbolic.RecordKeys.Row}

variable {g : Rows 6} {K : Rows 9} {next : ℕ → ℕ} {s t : Desk}

def insertAndPublish : Code37 := .seq 0 (taggedEntry.bank 2) publishReports

set_option maxRecDepth 4096 in
theorem insertAndPublish_runs (v : Tagged hs hp j) (p : Point) (big room fresh_)
    (s : Desk) (wait : Waiting v d db ids (handles (ports s)) m w H mate)
    (eq : s.heap=w ∪ frame) (dis : w.Disjoint frame)
    (fixed : StaticRows g H w mate) (ends : Bookends c g fb s)
    (cards : ∀q∈v.data.live,Paired c H w mate d q)
    (x : s.reg 0=.scalar p.1) (y : s.reg 1=.scalar p.2)
    (arg : s.reg 32=exponent c p) (handle : s.reg 33=incidence c p)
    (active : c.line (c.tag p)) (tag : c.tag=(v.add p big room fresh_).ret.book.tag) :
    let b := (v.add p big room fresh_).ret
    let job := Journal.emitAdd v p big room fresh_
    ∃t k z K next d' e js,
      insertAndPublish.Runs s t (2169*(j+1)+80056*job.primary+1222) (s.size+334*job.primary+25) ∧
      Waiting b d' e js (handles (ports t)) k z K next ∧ t.heap=z ∪ frame ∧ z.Disjoint frame ∧
      Spared H w mate K z next ∧ t.reg 35=s.reg 35 ∧ t.reg 36=s.reg 36 ∧
      db.Extends e ∧ (∀q∈v.data.live,d'.base q=d.base q) ∧
      (∀q∈b.data.live,Paired c K z next d' q) ∧ Writer.Ready c (fixedRows K z next) fb (t.reg 19) job.journal.ret := by
  obtain ⟨a,k,u,K,next,d',e,js,init_,occ,ext,cmds,grow,base,loc,safe⟩ :=
    packed_entry_kept v p big room fresh_ (entryPanel s) wait eq dis cards x y arg handle active
  let r : Desk := a.extend (s.extra (R:=35) (K:=2))
  have back : entryPanel r=a := Store.base_extend a _
  have seen : Occupied (v.add p big room fresh_).ret d' e js (ports r) k u frame K next := by
    unfold ports
    rw [back];exact occ
  have cuts : Bookends c (fixedRows K u next) fb r := ends.reuse (fixed.kept ext).fixed rfl rfl
  have queue := inbox_fixed occ.start.data.heap cmds loc safe
  obtain ⟨t,z,write,done_,union,apart,more,top,bot,result⟩ :=
    publishReports_runs r big seen (packed_live occ.start.data.heap) cuts queue
  rw [tag,Native.queue_meaning v p big room fresh_] at result
  have bank := taggedEntry.bank_runs (s.extra (R:=35) (K:=2)) init_
  unfold entryPanel at bank
  rw [Store.extend_base] at bank
  have full := Routine.seq_runs 0 bank write
  have vol := Writer.queue_volume v p big room fresh_
  dsimp only at vol
  refine ⟨t,k,z,K,next,d',e,js,full.mono (by omega) ?_,done_,union,apart,ext.more more,top,bot,
    grow,base,fun q mem => (loc q mem).more more,result⟩
  have cap : r.size≤s.size+328*(Journal.emitAdd v p big room fresh_).primary+13 :=
    init_.output_size
  change max (s.size+_+_) (r.size+_)≤_
  omega

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
