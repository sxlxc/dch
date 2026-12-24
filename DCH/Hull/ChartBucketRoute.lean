module

public import DCH.Hull.ChartBucketPath
import Mathlib.Tactic

/-! One physical branch of chunk location. Two exact tagged comparisons
route both keys or stop at their separating fork. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Locate
open PointerMachine HeapFrame IntervalTree
open Sentinels.Symbolic.RecordKeys
open Merger.Physical.BridgeCode (Script Atom ops assign)
open BucketMemory.Native.Historical (SideAt Encoded compare_runs)
open scoped Classical
local notation "p" => NavigationRoute.port

def choose : Code := .branch (.less (p 7) (p 5)) (.atom (.read (p 3) 2 (p 3)))
  (.branch (.less (p 8) (p 5)) (.atom (.read (p 3) 3 (p 3))) (assign (.clear (p 3))))
def fork : Program := .seq (p 4) (BucketMemory.Native.Historical.compare 2 6 7)
  (.seq (p 4) (BucketMemory.Native.Historical.compare 6 1 8) (choose.code (p 4)))

structure Ready (s : Full) (lo hi page cursor : Word) : Prop where
  page_ : s.reg (p 0)=page
  left : s.reg (p 1)=lo
  right : s.reg (p 2)=hi
  cursor_ : s.reg (p 3)=cursor
  null : s.reg (p 4)=.nil
  zero : s.reg (p 5)=.scalar 0

theorem Ready.same {s t : Full} {a b v w} (ready : Ready s a b v w)
    (keep : ∀j : Fin 47,j.val<6 → t.reg (p j)=s.reg (p j)) : Ready t a b v w :=
  ⟨(keep 0 (by decide)).trans ready.page_,(keep 1 (by decide)).trans ready.left,
    (keep 2 (by decide)).trans ready.right,(keep 3 (by decide)).trans ready.cursor_,
    (keep 4 (by decide)).trans ready.null,(keep 5 (by decide)).trans ready.zero⟩

private theorem less {s : Full} {j : Fin 47} {o : Ordering}
    (sign : s.reg (p j)=Encoded o) (zero : s.reg (p 5)=.scalar 0) :
    (Comparison.less (p j) (p 5)).target s=some (decide (o=.lt)) := by
  cases o <;> norm_num [Comparison.target,sign,zero,Encoded,Perturb.Sparse.Physical.encode]

private theorem choose_exec {s : Full} {i row l r} {lo hi a b : Key}
    (cursor : s.reg (p 3)=.ptr i) (rd : s.heap.lookup i=some row)
    (left : row 2=.ptr l) (right : row 3=.ptr r) (zero : s.reg (p 5)=.scalar 0)
    (first : s.reg (p 7)=Encoded (test (.key hi) (.separator a b)).ret)
    (second : s.reg (p 8)=Encoded (test (.separator a b) (.key lo)).ret) :
    choose.exec s = some (s.put (p 3) (branch l r (side lo hi a b).ret.1)) := by
  by_cases x : (test (.key hi) (.separator a b)).ret=.lt <;>
    by_cases y : (test (.separator a b) (.key lo)).ret=.lt <;>
    simp [choose,Script.exec,Atom.exec,assign,Assignment.eval,less first zero,less second zero,x,y,
      cursor,rd,left,right,side,branch]

theorem fork_runs {s : Full} {fb tag lo hi a b i row l r x y z page} {N : ℕ}
    (limit : NavigationCompare.clock≤N) (good : fb.Valid tag)
    (ready : Ready s (.ptr x) (.ptr y) page (.ptr i))
    (rd : s.heap.lookup i=some row) (left : row 2=.ptr l) (right : row 3=.ptr r)
    (input : s.reg (p 6)=.ptr z)
    (lo_ : SideAt fb tag s.heap x (.key lo)) (hi_ : SideAt fb tag s.heap y (.key hi))
    (mid : SideAt fb tag s.heap z (.separator a b)) :
    ∃t,fork.Runs s t (2*N+19) s.size ∧ t.heap=s.heap ∧
      Ready t (.ptr x) (.ptr y) page (branch l r (side lo hi a b).ret.1) := by
  obtain ⟨u,first,heap,sign,keep⟩ := compare_runs s 2 6 7 good hi_.2 mid.2 hi_.1 mid.1 ready.right input
  have start : Ready u (.ptr x) (.ptr y) page (.ptr i) :=
    ready.same fun j hj => keep j (by intro eq;subst j;contradiction)
  obtain ⟨v,second,heap',sign',keep'⟩ := compare_runs u 6 1 8 good mid.2 lo_.2 (heap ▸ mid.1)
    (heap ▸ lo_.1) ((keep _ (by decide)).trans input) start.left
  have after_ : Ready v (.ptr x) (.ptr y) page (.ptr i) :=
    start.same fun j hj => keep' j (by intro eq;subst j;contradiction)
  have go := choose_exec after_.cursor_ ((heap'.trans heap) ▸ rd) left right after_.zero
    ((keep' _ (by decide)).trans sign) sign'
  have full := Routine.seq_runs (p 4) (first.mono (Nat.add_le_add_right limit 7) le_rfl)
    (Routine.seq_runs (p 4) (second.mono (Nat.add_le_add_right limit 7) le_rfl) (choose.sound (p 4) go).1)
  have size : u.size=s.size := congrArg (fun h => h.keys.card) heap
  have size' : v.size=u.size := congrArg (fun h => h.keys.card) heap'
  refine ⟨_,full.mono (by change N+7+1+(N+7+1+3)≤_;omega) (by omega),heap'.trans heap,?_⟩
  rcases after_ with ⟨page_,lx,hy,_,nil,zero⟩
  constructor <;> simp [Store.put] <;> assumption

end DCH.Primal.Physical.ChartIndex.Buckets.Locate
