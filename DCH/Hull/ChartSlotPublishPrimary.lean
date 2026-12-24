module

public import DCH.Hull.ChartSlotPublishEnsure
import Mathlib.Tactic

/-! The same program initializes its own cut records on first use and re-enters a populated controller on later calls. -/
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

structure Layout (c : Config) (v : Tagged hs hp j) (d : JoinDelete.Physical.Directory)
    (db : Slot.Table (epochHeight j)) (ids : List ℕ) (s : Desk) (m w : Rows 6)
    (H : Rows 9) (mate : ℕ → ℕ) (r : Option FallbackRow) : Prop where
  ranks : Waiting v d db ids (handles (ports s)) m w H mate
  cuts : Cuts c H w mate s r
  points : ∀q∈v.data.live,Paired c H w mate d q

def publishPrimary : Code37 := .seq 0 ensureCuts insertAndPublish

variable {r : Option FallbackRow}

set_option maxRecDepth 4096 in
theorem publishPrimary_runs (v : Tagged hs hp j) (p : Point) (big room fresh_)
    (s : Desk) (ok : Layout c v d db ids s m w H mate r)
    (eq : s.heap=w ∪ frame) (dis : w.Disjoint frame)
    (x : s.reg 0=.scalar p.1) (y : s.reg 1=.scalar p.2)
    (arg : s.reg 32=exponent c p) (handle : s.reg 33=incidence c p)
    (active : c.line (c.tag p)) (tag : c.tag=(v.add p big room fresh_).ret.book.tag) :
    let b := (v.add p big room fresh_).ret
    let job := Journal.emitAdd v p big room fresh_
    let row := ensureRow c p r
    ∃t k z K next d' e js,
      publishPrimary.Runs s t (2169*(j+1)+80056*job.primary+1408) (s.size+334*job.primary+30) ∧
      Layout c b d' e js t k z K next (some row) ∧ t.heap=z ∪ frame ∧ z.Disjoint frame ∧
      Spared H w mate K z next ∧ db.Extends e ∧ (∀q∈v.data.live,d'.base q=d.base q) ∧
      Writer.Ready c (fixedRows K z next) row (t.reg 19) job.journal.ret := by
  obtain ⟨u,y',setup,params,wait,split_,apart,ext,g,fixed,ends⟩ :=
    ensureCuts_runs (p:=p) s ok.ranks eq dis ok.cuts x y arg
  obtain ⟨t,k,z,K,next,d',e,js,run,done_,heap,sep,safe,top,bot,grow,base,loc,result⟩ :=
    insertAndPublish_runs v p big room fresh_ u wait split_ apart fixed ends
      (fun q hq => (ok.points q hq).more ext)
      (params.x.trans x) (params.y.trans y) (params.arg.trans arg) (params.line.trans handle)
      active tag
  have cap := setup.output_size
  have full := Routine.seq_runs 0 setup run
  refine ⟨t,k,z,K,next,d',e,js,full.mono (by omega) (by omega),
    ⟨done_,⟨g,fixed.kept safe,ends.change top bot⟩,loc⟩,heap,sep,⟨?_⟩,grow,base,result⟩
  intro i hi off
  obtain ⟨row,rd⟩ := Finmap.mem_iff.mp hi
  have held := ext _ _ rd
  obtain ⟨keep,free⟩ := safe.spare _ (Finmap.mem_of_lookup_eq_some held) off
  exact ⟨keep.trans (held.trans rd.symm),free⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
