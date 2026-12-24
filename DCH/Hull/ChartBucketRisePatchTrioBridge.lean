module

public import DCH.Hull.ChartBucketRisePatchTrioPort
import Mathlib.Tactic

/-! The register map for the split machine protects the degree, the packet pointer, the current packet and the retiring lines. -/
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

theorem bridge_saved (s : Adapter.State) {t : Machine} {time space}
    (exec : execute.Runs (((base s).extend ((wide s).extra (K:=16))).extend ((input s).extra (K:=width_))) t time space) :
    ∃u,bridge.Runs s u time space ∧ u.heap=t.heap ∧
      u.reg (key 0)=t.reg (regs (slot_ 0)) ∧ u.reg (key 1)=t.reg (regs (slot_ 1)) ∧
      u.reg (pin degreeSlot)=s.reg (pin degreeSlot) ∧ ∀j,u.reg (lane j)=s.reg (lane j) := by
  obtain ⟨u,run,heap,ptr,nav,keep⟩ := bridge_runs s exec
  refine ⟨u,run,heap,ptr,nav,?_,keep⟩
  unfold base at exec;rw [Store.extend_base] at exec
  unfold wide at exec;rw [Store.extend_base] at exec
  unfold input at exec
  have same := RegisterMap.runs execute index s.reg exec
  rw [RegisterMap.store_gather] at same
  rw [PairPage.identical run same]
  exact RegisterMap.outside index s.reg t.reg degree_out

theorem save_more (s : Adapter.State) :
    ∃t : Renew.Mem,∃e : Fin width_→Word,save.Runs s (t.extend e) 4 s.size ∧ t.heap=s.heap ∧
      t.reg (Renew.high 1)=s.reg (key 0) ∧ t.reg (Renew.high 2)=s.reg (key 1) ∧
      t.reg degreeSlot=s.reg (pin degreeSlot) ∧
      ∀j,j≠1 → j≠2 → t.reg (Renew.high j)=s.reg (lane j) := by
  let u := s.base (K:=width_)
  let v := (u.put (Renew.high 1) (u.reg (Renew.low 0))).put (Renew.high 2) (u.reg (Renew.low 1))
  have ev : Feed.save.exec u=some v := by
    simp [Feed.save,ops,Script.exec,Atom.exec,Assignment.eval,v,Store.put]
  have run := (Feed.save.code (Renew.high 6)).bank_runs (s.extra (K:=width_)) (Feed.save.sound _ ev).1
  unfold u at run;rw [Store.extend_base] at run
  refine ⟨v,_,run,rfl,?_,?_,?_,?_⟩
  · simp [v,Store.put];rfl
  · simp [v,Store.put];rfl
  · simp [v,Store.put];rfl
  · intro j ne off
    simp [v,Store.put,ne,off];rfl

theorem promote_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (large : 256≤c.exponent) (logical : Packet.Current c epoch)
    (old : Framed c m before.heap frame epoch fb q z a w) (valid : Checked c epoch z)
    (clear : ∀i,marker (mask before.heap frame.keys) a.descriptor=some (.ptr i) → i∉q.keys)
    (active : ∀i,c.active i → i∈epoch.tree.root.nodes)
    (full : 2*degree c.exponent≤z.2.arity) (different : order c x 1 z≠.eq)
    (cursor : Cursor c w (.ptr j) before) (field : Fin 6) (rd : q.lookup j=some row)
    (ptr : row field=.ptr i) (extra : Fin width_→Word)
    (arg : SideAt fb c.tag q i (.key (Key.named c.tag x)))
    (degree_ : before.reg degreeSlot=.scalar ((degree c.exponent:ℕ):ℝ)) :
    ∃t : Renew.Mem,∃e : Fin width_→Word,∃P b' n,(promote field).Runs (before.extend extra) (t.extend e) n
        (peak before.size c epoch x) ∧ Cursor P (t.reg (Renew.high 2)) (.ptr j) t ∧
      Pins before t ∧ t.reg degreeSlot=before.reg degreeSlot ∧
      ExecutedRoot c P b' epoch x fb q frame before.heap t.heap (t.reg (Renew.high 2)) ∧
      Charged M c P epoch x m b' n (budget N M c epoch x+17) := by
  obtain ⟨u,first,heap,key_,root_,side,d,degreeKeep,held⟩ := prepareRoot_runs old cursor field rd ptr extra
  have start : (base u).heap=before.heap := heap
  obtain ⟨t,P,b',n,go,ptr_,done,paid⟩ := trio_execute limit compareTime large logical (start.trans old.split.1)
    old.split.2 old.edit ((wide u).extra (K:=16)) ((input u).extra (K:=width_)) clear active full different
    valid.cached valid.limit arg key_ root_ side (d.trans degree_)
  obtain ⟨v,run,eq,r₀,r₁,steady,keep⟩ := bridge_saved u go
  obtain ⟨out,e,last,final_,root,nav,end_,pins⟩ := save_more v
  have same : (base u).size=before.size := congrArg (fun h => h.keys.card) heap
  rw [same] at run
  have both := Routine.seq_runs (lane 6) first (Routine.seq_runs (lane 6) run last)
  have preserve (j) (ne : j≠1) (off : j≠2) : out.reg (Renew.high j)=before.reg (Renew.high j) :=
    (pins j ne off).trans ((keep _).trans (held _))
  refine ⟨out,e,P,b',_,both.mono le_rfl (max_le (by unfold peak;omega) (max_le le_rfl run.output_size)),
    ⟨root.trans (r₀.trans ptr_),rfl,(preserve 4 (by decide) (by decide)).trans cursor.current,
      (preserve 5 (by decide) (by decide)).trans cursor.zero,(preserve 6 (by decide) (by decide)).trans cursor.flag⟩,
    ⟨preserve 0 (by decide) (by decide),preserve 3 (by decide) (by decide)⟩,
    end_.trans (steady.trans degreeKeep),?_,paid.more (by omega)⟩
  rw [final_,eq,nav,r₁,←start]
  exact done

end Adapter

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
