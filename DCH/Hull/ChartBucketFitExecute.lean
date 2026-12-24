module

public import DCH.Hull.ChartBucketFitFrame
import Mathlib.Tactic

/-! A complete executable command for any endpoint fitting under the
current height-one root. Its price and peak heap use the same bounds
as the first-parent worker. It requires no execution or arranged
post-search data as input, and it returns a writable parent. -/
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
variable {s t : PairPage.Mem} {i next d n : ℕ} {y : Child} {q' : Rows 6} {p : Cell} {e : Entry}
variable {w : Word}
open Merger.Physical.BridgeCode (Script Atom ops)
variable {N M : ℕ}
local notation "ρ" => NavigationRoute.port
variable {src dst out : Full}

def level : WideProg := RegisterMap.program repair mapRegs
def execute : WideProg := .seq (port 46) (descend.bank 16) level

theorem descend_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (old : Ready c m src.heap epoch fb source z a w)
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x))) (query : src.reg (ρ 22)=.ptr i)
    (page : src.reg (ρ 20)=c.root) (side_ : src.reg (ρ 21)=w) :
    ∃dst,descend.Runs src dst (steps N M c x z) (src.size+1+count c x 1 z) ∧
      dst.heap=src.heap ∧ LocalInput c x z i (small dst) := by
  obtain ⟨v,first,decided,zero,_⟩ := search_runs (k:=0) limit compareTime src old.archive old.stable
    old.root_ x (input.mono old.payload) query page side_ (fun _ => .nil)
  obtain ⟨u,second,same,args⟩ := recover_runs decided zero
  obtain ⟨dst,last,heap,ready⟩ := flush decided same args
  have all := Routine.seq_runs (ρ 46) first (Routine.seq_runs (ρ 46) second last)
  have sz := first.output_size
  change v.size≤src.size+1+count c x 1 z at sz
  have cap := second.output_size
  exact ⟨dst,all.mono (by change searchTime N M c x 1 z+1+_≤_;unfold steps;omega) (max_le le_rfl (max_le sz (cap.trans sz))),heap,ready⟩

theorem repair_framed {frame own : Rows 6} (union : s.heap=own ∪ frame) (dis : own.Disjoint frame)
    (old : Ready c m own epoch fb source z a w) (e : Fin 16→Word)
    (cached : Cached epoch.tree.extents 1 z) (room : z.2.arity<2*degree c.exponent)
    (unused : ¬c.active (epoch.tree.fresh+1))
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x))) (args : LocalInput c x z i s) :
    ∃v post b y a',repair.Runs (s.extend e) v (price_ c epoch x+8) (s.size+cap c epoch x) ∧
      v.reg 0=post.root ∧ Preserves frame v.heap ∧ Retained c s.heap v.heap ∧
      Done c post m b epoch fb x source z y a' (mask v.heap frame.keys) (v.reg 1) := by
  have wide := old.attach (k:=s.heap) (by rw [union];exact First.retain _ _)
  have check : equal_.target (s.extend e)=some (decide (order c x 1 z=.eq)) := by
    have two : (s.extend e).reg 2=s.reg 2 := low s e 2
    have zero : (s.extend e).reg 46=s.reg 46 := low s e 46
    simp only [equal_,Comparison.target,two,zero,args.sign,args.zero]
    cases order c x 1 z <;> norm_num [Perturb.Sparse.Physical.encode]
  by_cases hit : order c x 1 z=.eq
  · rw [decide_eq_true_eq.mpr hit] at check
    have branch := Routine.branch_runs (P:=Routine.skip _ _) (Q:=add) check (Routine.skip_runs _)
    obtain ⟨v,back,heap,root_,link⟩ := output_runs (u:=s.extend e) wide ((low s e 45).trans args.head)
    have all := Routine.seq_runs 62 branch back
    refine ⟨v,c,m,z,a,all.mono (by omega) (by rw [show (s.extend e).size=s.size from rfl];omega),root_,?_⟩
    rw [link,heap]
    change Preserves frame s.heap ∧ Retained c s.heap s.heap ∧ Done c c m m epoch fb x source z z a (mask s.heap frame.keys) w
    rw [masked_frame union dis]
    refine ⟨by rw [union];exact First.recover dis,fun _ _ => rfl,?_⟩
    refine ⟨?_,Continuation.id ..,?_,fun _ h => Or.inl h,fun _ h => ⟨h,rfl,rfl⟩,rfl,by omega⟩
    · rw [inserted_hit old.root_ cached hit];exact old.hit
    · rw [inserted_hit old.root_ cached hit];exact le_rfl
  · rw [decide_eq_false_iff_not.mpr hit] at check
    obtain ⟨v,post,b,y,a',w',go,ptr,preserve,labels,done⟩ := add_framed union dis old e cached room unused input args hit
    have branch := Routine.branch_runs (P:=Routine.skip _ _) (Q:=add) check go
    obtain ⟨u,back,heap,root_,link⟩ := output_runs (done.ready.attach (mask_keep _ _)) ptr
    have all := Routine.seq_runs 62 branch back
    have bound := go.output_size
    refine ⟨u,post,b,y,a',all.mono (by omega) (by rw [show (s.extend e).size=s.size from rfl];omega),root_,?_⟩
    rw [link,heap];exact ⟨preserve,labels,done⟩

theorem repair_runs (old : Ready c m s.heap epoch fb source z a w) (e : Fin 16→Word)
    (cached : Cached epoch.tree.extents 1 z) (room : z.2.arity<2*degree c.exponent)
    (unused : ¬c.active (epoch.tree.fresh+1))
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x))) (args : LocalInput c x z i s) :
    ∃v post b y a',repair.Runs (s.extend e) v (price_ c epoch x+8) (s.size+cap c epoch x) ∧
      v.reg 0=post.root ∧ Done c post m b epoch fb x source z y a' v.heap (v.reg 1) := by
  obtain ⟨v,post,b,y,a',run,ptr,_,_,done⟩ :=
    repair_framed Finmap.union_empty.symm (Finmap.disjoint_empty _).symm old e cached room unused input args
  rw [Finmap.keys_empty,mask_empty] at done
  exact ⟨v,post,b,y,a',run,ptr,done⟩

theorem level_runs {v : Split.Log.Mem} {e : Fin 16→Word} {time peak}
    (run : repair.Runs (take dst e) v time peak) :
    ∃out,level.Runs (dst.extend e) out time peak ∧ out.heap=v.heap ∧
      out.reg (port 0)=v.reg 0 ∧ out.reg (port 1)=v.reg 1 := by
  rw [←view] at run
  have call := RegisterMap.runs repair mapRegs (dst.extend e).reg run
  rw [RegisterMap.store_gather] at call
  exact ⟨_,call,rfl,RegisterMap.inside mapRegs _ _ 0,RegisterMap.inside mapRegs _ _ 1⟩

theorem execute_framed {own frame : Rows 6} (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (union : src.heap=own ∪ frame) (dis : own.Disjoint frame)
    (old : Ready c m own epoch fb source z a w) (e : Fin 16→Word)
    (cached : Cached epoch.tree.extents 1 z) (room : z.2.arity<2*degree c.exponent)
    (unused : ¬c.active (epoch.tree.fresh+1))
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x))) (query : src.reg (ρ 22)=.ptr i)
    (page : src.reg (ρ 20)=c.root) (side_ : src.reg (ρ 21)=w) :
    ∃out post b y a',execute.Runs (src.extend e) out (budget N M c epoch x) (space src c epoch x) ∧
      out.reg (port 0)=post.root ∧ Preserves frame out.heap ∧ Retained c src.heap out.heap ∧
      Done c post m b epoch fb x source z y a' (mask out.heap frame.keys) (out.reg (port 1)) := by
  have wide := old.attach (k:=src.heap) (by rw [union];exact First.retain _ _)
  obtain ⟨dst,seek,heap,args⟩ := descend_runs limit compareTime wide input query page side_
  have split_ : (small dst).heap=own ∪ frame := heap.trans union
  obtain ⟨v,post,b,y,a',run,ptr,keep,labels,done⟩ := repair_framed split_ dis old e cached room unused input args
  obtain ⟨out,upper,eq,root_,side⟩ := level_runs (dst:=dst) run
  change Retained c dst.heap v.heap at labels
  rw [heap] at labels
  have all := Routine.seq_runs (port 46) (descend.bank_runs e seek) upper
  refine ⟨out,post,b,y,a',?_,root_.trans ptr,by rw [eq,side];exact ⟨keep,labels,done⟩⟩
  have price := expense_le (c:=c) N x old.root_
  have len := count_le (c:=c) x old.root_
  have size : (small dst).size=src.size := congrArg (fun h => h.keys.card) heap
  apply all.mono
  · unfold steps price_ budget searchTime Seek.price
    rw [Nat.add_mul (factor N)]
    omega
  · unfold space cap
    omega

theorem execute_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (old : Ready c m src.heap epoch fb source z a w) (e : Fin 16→Word)
    (cached : Cached epoch.tree.extents 1 z) (room : z.2.arity<2*degree c.exponent)
    (unused : ¬c.active (epoch.tree.fresh+1))
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x))) (query : src.reg (ρ 22)=.ptr i)
    (page : src.reg (ρ 20)=c.root) (side_ : src.reg (ρ 21)=w) :
    ∃out post b y a',execute.Runs (src.extend e) out (budget N M c epoch x) (space src c epoch x) ∧
      out.reg (port 0)=post.root ∧ Done c post m b epoch fb x source z y a' out.heap (out.reg (port 1)) := by
  obtain ⟨v,post,b,y,a',run,ptr,_,_,done⟩ := execute_framed limit compareTime
    Finmap.union_empty.symm (Finmap.disjoint_empty _).symm old e cached room unused input query page side_
  rw [Finmap.keys_empty,mask_empty] at done
  exact ⟨v,post,b,y,a',run,ptr,done⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
