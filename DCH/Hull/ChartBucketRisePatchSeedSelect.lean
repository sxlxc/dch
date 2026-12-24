module

public import DCH.Hull.ChartBucketRisePatchFullMiss
import Mathlib.Tactic

/-! Carry the editability certificate across lookup, local repair, and the full split branch. -/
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




theorem small_access {last : Word}
    (old : Ready c m own epoch fb source z a w)
    (cached : Cached epoch.tree.extents 1 z)
    (fits : order c x 1 z=.eq ∨ z.2.arity<2*degree c.exponent)
    (finite : ∀j,c.active j → j<epoch.tree.fresh)
    (done : Finished c P b' epoch x fb source frame h k last) :
    EditableAt P b' k frame source (Split.inserted c epoch x) fb := by
  rcases done.again with ⟨_,_,ready,checked⟩ | ⟨_,_,_,_,_,_,top,_⟩
  · exact ⟨_,_,_,_,ChildEdit.Ancestor.accessible_root (ChildEdit.Ancestor.from_ready ready checked)⟩
  by_cases hit : order c x 1 z=.eq
  · rw [inserted_hit old.root_ cached hit] at top
    change epoch.tree.root=_ at top
    rw [old.root_] at top
    have : 1=2 := (Sentinels.Symbolic.Root.live.inj top).1
    omega
  obtain ⟨_,one_,_⟩ := single epoch x (order c x 1 z) (fits.resolve_left hit)
  obtain ⟨_,seat⟩ := old.seat x
  have ne : (site c x z).entry.data.1≠epoch.tree.fresh+1 := by have := finite _ seat.live;omega
  rw [inserted old.root_ cached ne rfl hit one_] at top
  have : 1=2 := (Sentinels.Symbolic.Root.live.inj top).1
  omega

private theorem addbranch (n f : ℕ) : (n+2)+(f+304)≤n+(f+306) := by omega

private theorem addsetup (n f : ℕ) : (4+1+n)+(f+306)≤n+(f+311) := by
  rw [Nat.add_comm (4+1) n,Nat.add_assoc,Nat.add_comm (4+1) (f+306)]

theorem choose_access (compareTime : NavigationCompare.clock=M) (large : 256≤c.exponent)
    (logical : Packet.Current c epoch) (union : s.heap=own ∪ frame) (dis : own.Disjoint frame)
    (old : Ready c m own epoch fb source z a w) (e : Fin 16→Word) (extra : Fin width_→Word)
    (cached : Cached epoch.tree.extents 1 z) (finite : ∀j,c.active j → j<epoch.tree.fresh)
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x))) (args : LocalInput c x z i s)
    (degree_ : s.reg 26=.scalar ((degree c.exponent:ℕ):ℝ))
    (twice : s.reg 41=.scalar ((2*degree c.exponent:ℕ):ℝ)) :
    ∃t P b' n,choose.Runs ((s.extend e).extend extra) t n (peak s.size c epoch x) ∧
      t.reg (slot_ 0)=P.root ∧ Finished c P b' epoch x fb source frame s.heap t.heap (t.reg (slot_ 1)) ∧
      Charged M c P epoch x m b' n (price c epoch x+306) ∧
      EditableAt P b' t.heap frame source (Split.inserted c epoch x) fb := by
  obtain ⟨hit,capacityTest⟩ := tests e extra args twice
  let arg := (s.extend e).extend extra
  have bounded : arg.size≤peak s.size c epoch x := by change s.size≤_;unfold peak;omega
  by_cases fits : order c x 1 z=.eq ∨ z.2.arity<2*degree c.exponent
  · obtain ⟨t,P,b',n,go,ptr,done,paid⟩ := small_runs M union dis old e extra cached fits finite input args
    have next := small_access old cached fits finite done
    refine ⟨t,P,b',n+2,?_,ptr,done,paid.more (addbranch n (price c epoch x)),next⟩
    by_cases same : order c x 1 z=.eq
    · rw [decide_eq_true_eq.mpr same] at hit
      exact (Routine.branch_runs (P:=repair.bank width_) (Q:=capacity) hit go).mono (Nat.le_succ _) (max_le bounded le_rfl)
    rw [decide_eq_false_iff_not.mpr same] at hit
    rw [decide_eq_false_iff_not.mpr (Nat.not_le.mpr (fits.resolve_left same))] at capacityTest
    have skip := Routine.branch_runs (P:=fullMiss) (Q:=repair.bank width_) capacityTest go
    exact (Routine.branch_runs (P:=repair.bank width_) (Q:=capacity) hit skip).mono
      le_rfl (max_le bounded (max_le bounded le_rfl))
  · obtain ⟨different,no⟩ := not_or.mp fits
    have full := Nat.le_of_not_lt no
    rw [decide_eq_false_iff_not.mpr different] at hit
    rw [decide_eq_true_eq.mpr full] at capacityTest
    obtain ⟨t,P,b',n,go,ptr,done,paid,next⟩ := fullMiss_access compareTime large logical union dis old e extra
      cached full finite input args different degree_
    have split_ := Routine.branch_runs (P:=fullMiss) (Q:=repair.bank width_) capacityTest go
    have both := Routine.branch_runs (P:=repair.bank width_) (Q:=capacity) hit split_
    exact ⟨t,P,b',_,both.mono le_rfl (max_le bounded (max_le bounded le_rfl)),ptr,done,paid.more (addbranch n (price c epoch x)),next⟩


theorem local_access (compareTime : NavigationCompare.clock=M) (large : 256≤c.exponent)
    (logical : Packet.Current c epoch) (union : s.heap=own ∪ frame) (dis : own.Disjoint frame)
    (old : Ready c m own epoch fb source z a w) (e : Fin 16→Word) (extra : Fin width_→Word)
    (cached : Cached epoch.tree.extents 1 z) (finite : ∀j,c.active j → j<epoch.tree.fresh)
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x))) (args : LocalInput c x z i s)
    (degree_ : e 15=.scalar ((degree c.exponent:ℕ):ℝ)) :
    ∃t P b' n,localEdit.Runs ((s.extend e).extend extra) t n (peak s.size c epoch x) ∧
      t.reg (slot_ 0)=P.root ∧ Finished c P b' epoch x fb source frame s.heap t.heap (t.reg (slot_ 1)) ∧
      Charged M c P epoch x m b' n (price c epoch x+311) ∧
      EditableAt P b' t.heap frame source (Split.inserted c epoch x) fb := by
  have first : s.size≤peak s.size c epoch x := by unfold peak;omega
  obtain ⟨u,e',load,heap,prepared,d,d₂⟩ := setup e args degree_
  obtain ⟨t,P,b',n,go,ptr,done,paid,next⟩ := choose_access compareTime large logical (heap.trans union) dis old
    e' extra cached finite input prepared d d₂
  have all_ := Routine.seq_runs (slot_ 62) ((thresholds.code 62).bank_runs extra load) go
  have size : u.size=s.size := congrArg (fun h => h.keys.card) heap
  rw [size] at all_
  rw [heap] at done
  exact ⟨t,P,b',_,all_.mono le_rfl (max_le first le_rfl),ptr,done,paid.more (addsetup n (price c epoch x)),next⟩


end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
