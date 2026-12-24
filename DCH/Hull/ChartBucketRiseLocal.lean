module

public import DCH.Hull.ChartBucketRiseChoose
import Mathlib.Tactic

/-! Load the configured degree from the preserved bank and compute the
split threshold, then execute the dynamic decision. -/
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


def thresholds : Split.Log.Code := ops [.assignment (.copy 62 26),.assignment (.arithmetic .add 26 26 41)]
def localEdit : DeviceCode := .seq (slot_ 62) ((thresholds.code 62).bank width_) choose

theorem setup (e : Fin 16→Word) (args : LocalInput c x z i s)
    (deg : e 15=.scalar ((degree c.exponent:ℕ):ℝ)) :
    ∃s' : PairPage.Mem,∃e' : Fin 16→Word,(thresholds.code 62).Runs (s.extend e) (s'.extend e') 4 s.size ∧
      s'.heap=s.heap ∧ LocalInput c x z i s' ∧ s'.reg 26=.scalar ((degree c.exponent:ℕ):ℝ) ∧
      s'.reg 41=.scalar ((2*degree c.exponent:ℕ):ℝ) := by
  let v := s.extend e
  let t := (v.put 26 (.scalar ((degree c.exponent:ℕ):ℝ))).put 41 (.scalar ((2*degree c.exponent:ℕ):ℝ))
  have arg : v.reg 62=.scalar ((degree c.exponent:ℕ):ℝ) := deg
  have exec : thresholds.exec v=some t := by
    simp [thresholds,ops,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,Store.put,arg,t,two_mul]
  have run := (thresholds.sound 62 exec).1
  refine ⟨t.base (R:=47) (K:=16),t.extra (R:=47) (K:=16),?_,rfl,?_,rfl,rfl⟩
  · rw [Store.extend_base];exact run
  · exact ⟨args.query,args.page,args.sign,args.zero,args.head,args.arity⟩

private theorem fee (n f : ℕ) : (4+1+n)+(f+306)≤n+(f+311) := by
  rw [Nat.add_comm (4+1) n,Nat.add_assoc,Nat.add_comm (4+1) (f+306)]

theorem localEdit_runs (compareTime : NavigationCompare.clock=M) (large : 256≤c.exponent)
    (logical : Packet.Current c epoch) (union : s.heap=own ∪ frame) (dis : own.Disjoint frame)
    (old : Ready c m own epoch fb source z a w) (e : Fin 16→Word) (extra : Fin width_→Word)
    (cached : Cached epoch.tree.extents 1 z) (finite : ∀j,c.active j → j<epoch.tree.fresh)
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x))) (args : LocalInput c x z i s)
    (degree_ : e 15=.scalar ((degree c.exponent:ℕ):ℝ)) :
    ∃t P b' n,localEdit.Runs ((s.extend e).extend extra) t n (peak s.size c epoch x) ∧
      t.reg (slot_ 0)=P.root ∧ Finished c P b' epoch x fb source frame s.heap t.heap (t.reg (slot_ 1)) ∧
      Charged M c P epoch x m b' n (price c epoch x+311) := by
  have first : s.size≤peak s.size c epoch x := by unfold peak;omega
  obtain ⟨u,e',load,heap,prepared,d,d₂⟩ := setup e args degree_
  obtain ⟨t,P,b',n,go,ptr,done,paid⟩ := choose_runs compareTime large logical (heap.trans union) dis old
    e' extra cached finite input prepared d d₂
  have all_ := Routine.seq_runs (slot_ 62) ((thresholds.code 62).bank_runs extra load) go
  have size : u.size=s.size := congrArg (fun h => h.keys.card) heap
  rw [size] at all_
  rw [heap] at done
  exact ⟨t,P,b',_,all_.mono le_rfl (max_le first le_rfl),ptr,done,paid.more (fee n _)⟩

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
