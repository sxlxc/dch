module

public import DCH.Hull.ChartBucketRisePatchProbeBody
import Mathlib.Tactic

/-! Bill the extra descent and the split test within a constant multiple of the original symbolic key time. All split processing itself is charged separately by the history. -/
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


variable {r₀ : Base}
open ChildEdit.Ancestor.InPlacePort (init_degree advance_degree)

def rate (N M : ℕ) := 2*ChildEdit.Ancestor.InPlacePort.rate N M + 400
def allowance (N M : ℕ) (r₀ : Base) (pre : List Leaf) (rs : List Sentinels.Symbolic.Report) :=
  rate N M * (Renew.keys r₀.registry (r₀.atKeys pre) rs).time

theorem keyCost_le (N M : ℕ) (c : Config) (epoch : Epoch) (x : Leaf) :
    keyCost N M c epoch x≤2*fee N M c epoch x+180 := by
  unfold keyCost probeTime ChildEdit.Ancestor.InPlacePort.fee ChildEdit.Ancestor.directTime
  omega

theorem charge (N M : ℕ) (r₀ : Base) (pre : List Leaf) (rep : Sentinels.Symbolic.Report)
    (rs : List Sentinels.Symbolic.Report) :
    cost N M r₀ pre rep + 2 + allowance N M r₀ (pre++[rep.lo]++[rep.hi]) rs ≤
      allowance N M r₀ pre (rep::rs) := by
  let a := r₀.atKeys pre
  let c := r₀.registry
  have eq : (Renew.keys c a (rep::rs)).time =
      keyTime c a rep.lo+(keyTime c (Split.inserted c a rep.lo) rep.hi+
        (Renew.keys c (Feed.next c a rep) rs).time+1)+1 := rfl
  have paid := (ChildEdit.Ancestor.InPlacePort.account N M c a rep rs).1
  have first := keyCost_le N M c a rep.lo
  have second := keyCost_le N M c (Split.inserted c a rep.lo) rep.hi
  have lo : r₀.atKeys (pre++[rep.lo])=Split.inserted c a rep.lo := snoc ..
  have hi : r₀.atKeys (pre++[rep.lo]++[rep.hi])=Feed.next c a rep := by
    rw [Base.atKeys,snoc,snoc];rfl
  unfold cost keyPrice allowance
  rw [lo,hi]
  change keyCost N M c a rep.lo+keyCost N M c (Split.inserted c a rep.lo) rep.hi+7+2+
    rate N M*(Renew.keys c (Feed.next c a rep) rs).time ≤ rate N M*(Renew.keys c a (rep::rs)).time
  unfold ChildEdit.Ancestor.InPlacePort.bill ChildEdit.Ancestor.InPlacePort.debit at paid
  unfold rate
  simp only [Nat.add_mul,Nat.mul_assoc]
  have extra : (Renew.keys c (Feed.next c a rep) rs).time+2≤(Renew.keys c a (rep::rs)).time := by omega
  omega

end Probe
end Adapter
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
