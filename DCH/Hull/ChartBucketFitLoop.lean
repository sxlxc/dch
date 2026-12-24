module

public import DCH.Hull.ChartBucketFitDuo
import Mathlib.Tactic

/-! Follow an entire input list of reports while the root has room.
The cost of every endpoint includes its physical cursor and routing
storage. The space bound accumulates allocated rows left by earlier
edits in the list. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys hiding Report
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
variable {s t : PairPage.Mem} {i d n : ℕ} {y : Child} {q' : Rows 6} {p : Cell} {e : Entry}
variable {w : Word}

open Batch (atExtra Extras)
open PairPage (mask_lookup)
variable {e' : Extras} {out : Epoch}

namespace Feed
open Renew (high Cursor)
open Merger.Physical.BridgeCode (Script Atom ops)
open Sentinels.Symbolic (Report endpoints)

variable {frame : Rows 6} {N M : ℕ} {src dst : Renew.Mem} {rep : Report} {rs : List Report}
    {row : Batch.Cell} {ticket : Point→ℕ} {ids : List ℕ} {cur : Word}


def rate (N M : ℕ) := Seek.factor N+31000+Seek.base+M+25540
def work (N M : ℕ) (c : Config) (epoch : Epoch) (rs : List Report) :=
  rate N M*(Renew.keys c epoch rs).time
def growth (c : Config) (epoch : Epoch) (rs : List Report) := 44*(Renew.keys c epoch rs).time

theorem same_keys (cont : Continuation c post q q fb) (epoch : Epoch) (rs : List Report) :
    Stream.inserted post epoch rs=Stream.inserted c epoch rs ∧
    (Renew.keys post epoch rs).time=(Renew.keys c epoch rs).time := by
  unfold Stream.inserted Renew.keys
  rw [cont.point,cont.tag,cont.exponent];exact ⟨rfl,rfl⟩

theorem account (N M : ℕ) (c : Config) (epoch : Epoch) (rep : Report) (rs : List Report) :
    duration N M c epoch rep+6+2+work N M c (next c epoch rep) rs≤work N M c epoch (rep::rs) ∧
    peak c epoch rep+growth c (next c epoch rep) rs≤growth c epoch (rep::rs) := by
  have eq : (Renew.keys c epoch (rep::rs)).time =
      keyTime c epoch rep.lo+(keyTime c (Split.inserted c epoch rep.lo) rep.hi+
        (Renew.keys c (next c epoch rep) rs).time+1)+1 := rfl
  unfold work growth duration charge budget peak extra
  rw [eq]
  have bounds : Seek.factor N+31000≤rate N M := by unfold rate;omega
  have low := Nat.mul_le_mul_right (keyTime c epoch rep.lo) bounds
  have high := Nat.mul_le_mul_right (keyTime c (Split.inserted c epoch rep.lo) rep.hi) bounds
  have cap : Seek.base+M+25540≤rate N M := by unfold rate;omega
  simp only [Nat.mul_add,Nat.mul_one]
  omega

theorem loop_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (src : Renew.Mem) (old : Framed c m src.heap frame epoch fb q z a w) (valid : Checked c epoch z)
    (cursor : Cursor c w cur src) (input : Stream.Input c q fb ticket cur rs)
    (room : z.2.arity+2*rs.length≤2*degree c.exponent) :
    ∃dst post b y a',loop.Runs src dst (work N M c epoch rs) (src.size+growth c epoch rs) ∧
      Advanced c post m b epoch (Stream.inserted c epoch rs) fb q frame src dst .nil z y a' (2*rs.length) := by
  induction rs generalizing c m epoch src z a w cur with
  | nil =>
    have eq : cur=.nil := input
    subst cur
    have no : Renew.test.target src=some false := by
      simp [Renew.test,Comparison.target,cursor.zero,cursor.flag,ResidentCommands.marker]
    have least : 1≤work N M c epoch [] := by change 1≤rate N M*1;unfold rate;omega
    refine ⟨src,c,m,z,a,(Routine.while_done no).mono least (Nat.le_add_right ..),?_,valid,
      Continuation.id ..,?_,⟨rfl,rfl⟩,le_rfl,Nat.le_add_right ..,fun _ _ => rfl⟩
    · rw [cursor.nav];exact old
    · rw [cursor.nav];exact cursor
  | cons r rs ih =>
    obtain ⟨j,row,rfl,rd,both,_,rest⟩ := input
    have yes : Renew.test.target src=some true := by
      simp [Renew.test,Comparison.target,cursor.zero,cursor.flag,ResidentCommands.marker]
    rw [List.length_cons] at room
    obtain ⟨u,mid,f,t,d,run,done⟩ := body_runs limit compareTime old valid cursor (by omega) rd both
    have remaining := done.resume.born _ _ _ rest
    have capacity : t.2.arity+2*rs.length≤2*degree mid.exponent := by
      rw [done.resume.exponent]
      have := done.arity;omega
    obtain ⟨v,post,b,y,a',last,fin⟩ := ih u done.state done.cache done.cursor remaining capacity
    have all_ := Routine.while_step yes run last
    have size := run.output_size
    obtain ⟨same,time⟩ := same_keys done.resume (next c epoch r) rs
    rw [same] at fin
    obtain ⟨paid,bound⟩ := account N M c epoch r rs
    refine ⟨v,post,b,y,a',all_.mono ?_ ?_,fin.state,fin.cache,done.resume.trans fin.resume,fin.cursor,
      done.pins.trans fin.pins,fin.potential.trans done.potential,?_,
      done.descriptors.trans done.resume fin.descriptors⟩
    · unfold work at *
      rw [time];exact paid
    · unfold growth at *
      rw [time];omega
    · have first := done.arity
      have second := fin.arity
      rw [List.length_cons];omega

theorem program_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (src : Renew.Mem) (old : Framed c m src.heap frame epoch fb q z a (src.reg (high 2)))
    (valid : Checked c epoch z) (root : src.reg (high 1)=c.root)
    (input : Stream.Input c q fb ticket (src.reg (high 0)) rs)
    (room : z.2.arity+2*rs.length≤2*degree c.exponent) :
    ∃dst post b y a',program.Runs src dst (work N M c epoch rs+8) (src.size+growth c epoch rs) ∧
      Advanced c post m b epoch (Stream.inserted c epoch rs) fb q frame src dst .nil z y a' (2*rs.length) := by
  obtain ⟨u,init_,same,cursor⟩ := Renew.init src root
  have before : Framed c m u.heap frame epoch fb q z a (src.reg (high 2)) := by rw [same.heap];exact old
  obtain ⟨v,post,b,y,a',last,fin⟩ := loop_runs limit compareTime u before valid cursor input room
  have all_ := Routine.seq_runs (high 6) init_ last
  have size : u.size=src.size := congrArg (fun h => h.keys.card) same.heap
  have pin : Pins src u := ⟨same.kept _ (by decide),same.kept _ (by decide)⟩
  exact ⟨v,post,b,y,a',all_.mono (by omega) (by omega),
    fin.state,fin.cache,fin.resume,fin.cursor,pin.trans fin.pins,fin.potential,fin.arity,by rw [←same.heap];exact fin.descriptors⟩
end Feed

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
