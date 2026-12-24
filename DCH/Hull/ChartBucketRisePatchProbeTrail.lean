module

public import DCH.Hull.ChartBucketRisePatchProbeEdit
import Mathlib.Tactic

/-! The split history in a packet is a prefix of the same real execution throughout the physical endpoint loop. This makes the split charge telescope across reports. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open BucketMemory.Native.Historical (Preserves SideAt)
open NavigationChildren (Cell Spine)
open NavigationSpliceRepack (externalHeap)
open PairPage (Seat Named Child)
open scoped Classical

variable {c post : Config} {epoch : Epoch} {fb : Row} {x : Leaf} {z : Parent} {o : Ordering}
    {a : Layout} {r : Splice} {u v : Split.Log.Mem} {l : Side}
    {h k q source : Rows 6} {m b : Fleet}

variable {slot : ResidentFleet.Slot} {j side left_ right_ root : ℕ} {ord nav : List ℕ} {db : DB}
open BucketMemory.Native (Joint)
open NavigationSpliceRepack (localKept)
open PairPage (Bare plain mask mask_project kept_page mask_keep mask_keys hidden opaque_)
open QueryPageMachine (selected directory)
open HierarchySeekMachine (Held Handles)
variable {f : Named→ℕ} {cs : List Cell} {es : List Entry} {keys : ℕ→ℕ}
open NavigationChildren (cells)
variable {s t : PairPage.Mem} {i next d n : ℕ} {y : Child} {q' : Rows 6} {e : Entry}
variable {w : Word}

open Batch (atExtra Extras)
open PairPage (mask_lookup)
variable {e' : Extras} {out : Epoch}


variable {A : Finset ℕ} {frame own after : Rows 6}

namespace Rise
open NavigationPublishSplit (footprint)
open Shield (More marker)
open NavigationCommit (higher)
open Merger.Physical.BridgeCode (Script Atom ops)
variable {k' : Side} {ord' nav' : List ℕ} {p hd hd' : ℕ}

open Enrol (Book Added Vacant expand)
variable {P : Config} {w' : Fin 6→Word} {book : Book} {s' t' : PairPage.Mem}

variable {P' : Config} {m' b' : Fleet} {src dst after_ : Split.Log.Mem}
    {id_ : Branch→ℕ} {node other : Branch} {pick : Branch→ℕ}

open Split.Log (high)
variable {ev : Sentinels.Symbolic.Event} {N M : ℕ}

open Arena (clearedRows)
open Split.Log (estimate Raw)
variable {view : Rows 6}

variable {u' v' : Device} {e₀ : Fin width_→Word}

open Perturb Filter IntervalTree.BTree
variable {ticket : Point→ℕ} {ids : List ℕ} {rs : List Sentinels.Symbolic.Report} {η : ℝ}
local notation "ExecutedRoot" => ChildEdit.Ancestor.Executed


local notation "ρ" => NavigationRoute.port
variable {before_ found : Full}

open ChildEdit.Ancestor.InPlacePort (degreeSlot)
namespace Adapter
open Renew (Cursor)
open Feed (Pins)
variable {before afterM : Renew.Mem} {row : Batch.Cell}

open Sentinels.Symbolic (endpoints)
open ChildEdit.Ancestor (Endpoint)
open ChildEdit.Ancestor.InPlacePort (Allows Current suffixBill suffixSize suffix_runs suffix_same bill)
variable {rep : Sentinels.Symbolic.Report}


namespace Probe
open ChildEdit.Ancestor (Fits)
variable {height : ℕ} {nodeX : Sentinels.Symbolic.Tree (height+1)}
variable {probe_ : Full}


local notation "δ" => Renew.high
local notation "fee" => ChildEdit.Ancestor.InPlacePort.fee
local notation "space_" => ChildEdit.Ancestor.InPlacePort.space


open ChildEdit.Ancestor.InPlacePort (transfer_fits)

variable {pre suffix suffix' : List Leaf} {ref_ : Config} {mid : Renew.Mem}
  {time time' amount amount' : ℕ} {cur cur' : Word}
  {packet reports : List Sentinels.Symbolic.Report}

structure Base where
  registry : Config
  original : Epoch
  gone : List ℕ
  ticket : Point→ℕ
  reports : List Sentinels.Symbolic.Report

def Base.atKeys (r : Base) := interim r.registry r.original
def Base.valid (r : Base) :=
  Stream.Legal r.registry r.original r.gone r.ticket r.reports

structure Trail (M : ℕ) (r : Base) (c post : Config) (m b : Fleet) (pre suffix : List Leaf)
    (fb : Row) (q frame : Rows 6) (before afterM : Renew.Mem) (cur : Word) (time amount : ℕ) : Prop where
  state : Endpoint post b afterM.heap frame (r.atKeys suffix) fb q (afterM.reg (δ 2))
  resume : Buckets.Continuation c post q q fb
  cursor : Cursor post (afterM.reg (δ 2)) cur afterM
  pins : Pins before afterM
  degree_ : afterM.reg degreeSlot=before.reg degreeSlot
  retained : Retained c before.heap afterM.heap
  previous : ∀i,c.active i → post.active i ∧ post.page i=c.page i ∧
      post.registry.nodes.address (.head i)=c.registry.nodes.address (.head i)
  paid : ∀ᶠ η in PositiveLimit,∀p : Stream.Plan r.registry r.original η r.gone r.ticket r.reports,
    Split.Separated p.old →
      time+post.potential b (r.atKeys suffix)+clock M r.registry (past p pre)≤
        c.potential m (r.atKeys pre)+amount+clock M r.registry (past p suffix)

variable {r₀ : Base}

theorem Trail.mono (old : Trail M r₀ c post m b pre suffix fb q frame before afterM cur time amount)
    (h : time'+amount≤time+amount') :
    Trail M r₀ c post m b pre suffix fb q frame before afterM cur time' amount' := by
  refine { old with paid := ?_ }
  filter_upwards [old.paid] with η bound
  intro p sep
  have := bound p sep
  omega

theorem Trail.trans
    (one : Trail M r₀ c post m b pre suffix fb q frame before mid cur time amount)
    (two : Trail M r₀ post P b b' suffix suffix' fb q frame mid afterM cur' time' amount') :
    Trail M r₀ c P m b' pre suffix' fb q frame before afterM cur' (time+time') (amount+amount') := by
  refine ⟨two.state,one.resume.trans two.resume,two.cursor,one.pins.trans two.pins,
    two.degree_.trans one.degree_,one.retained.trans one.resume two.retained,?_,?_⟩
  · intro i live
    obtain ⟨now,old,prev⟩ := one.previous _ live
    obtain ⟨next_,here,ptr⟩ := two.previous _ now
    exact ⟨next_,here.trans old,ptr.trans prev⟩
  filter_upwards [one.paid,two.paid] with η first last
  intro p sep
  have a₁ := first p sep
  have a₂ := last p sep
  omega

theorem Trail.same (old : Endpoint c m before.heap frame (r₀.atKeys pre) fb q w)
    (heap : afterM.heap=before.heap)
    (nav : afterM.reg (δ 2)=w)
    (cur_ : Cursor c w cur afterM) (pins : Pins before afterM)
    (degree_ : afterM.reg degreeSlot=before.reg degreeSlot) (time : ℕ) :
    Trail M r₀ c c m m pre pre fb q frame before afterM cur time time := by
  refine ⟨by rw [heap,nav];exact old,Buckets.Continuation.id ..,by rw [nav];exact cur_,pins,
    degree_,by rw [heap];exact fun _ _ => rfl,fun _ live => ⟨live,rfl,rfl⟩,?_⟩
  filter_upwards [] with η
  intro p _
  omega

end Probe
end Adapter
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
