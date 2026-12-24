module

public import DCH.Hull.ChartBucketCarryRecovery
import Mathlib.Tactic

/-! Read the physical outer continuation and enter the carry loop.
This call starts immediately after allocation of the new leaf. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Carry
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open PageEditMachine (Ref Kept)
open NavigationBuildMachine (Bounds)
open NavigationChildren (Cell Spine)
open NavigationSpliceRepack (externalHeap)
open NavigationRepairFocus (prior following)
open NavigationPublishSplit (available Published)
open BucketMemory.Native.Historical (Preserves)
open scoped Classical

open Merger.Physical.BridgeCode (ops Script Atom)

def launch : Code := ops [.read 28 3 63,.assignment (.copy 26 64)]
def progress : Program := .seq 62 (launch.code 62) ascend
def climb : Program := .seq 62 (start.bank 2) progress

theorem launch_exec (s : Split.Log.Mem) (e : Fin 2→Word) {tail : Word} {r n : ℕ}
    (head : Header s.heap (s.reg 28) r n tail) :
    launch.exec (s.extend e)=some (pack s tail (s.reg 26)) := by
  obtain ⟨i,row,arg,rd,_,_,last⟩ := head
  have ptr : (s.extend e).reg 28=.ptr i := by
    change (s.extend e).reg (Fin.castAdd 2 28)=_;simp only [Store.extend,Fin.addCases_left,arg]
  have hit : (s.extend e).heap.lookup i=some row := rd
  have read : (Atom.read 28 3 63 : Atom 65 6).exec (s.extend e)=some ((s.extend e).put 63 tail) := by
    simp [Atom.exec,ptr,hit,last,Store.put]
  simp only [launch,ops,Script.exec,read,Option.bind_some]
  simp only [Atom.exec,Assignment.eval,Store.put,Option.bind_some,Option.some.injEq]
  refine congrArg₂ PointerMachine.Store.mk ?_ rfl
  funext j
  refine Fin.addCases (m:=63) (n:=2) ?_ ?_ j
  · intro i
    have x : Fin.castAdd 2 i≠63 := by intro h;have := congrArg Fin.val h;change i.val=63 at this;omega
    have y : Fin.castAdd 2 i≠64 := by intro h;have := congrArg Fin.val h;change i.val=64 at this;omega
    simp only [Function.update_of_ne x,Function.update_of_ne y,Store.extend,Fin.addCases_left]
  · intro i
    fin_cases i <;> rfl

theorem safe_extend {R K F a} {s : PointerMachine.Store R F} {e : Fin K→Word}
    (safe : Anchor.Free a s.reg) (more : Anchor.Free a e) : Anchor.Free a (s.extend e).reg := by
  intro i
  refine Fin.addCases (m:=R) (n:=K) ?_ ?_ i
  · intro j;simp only [Store.extend,Fin.addCases_left];exact safe j
  · intro j;simp only [Store.extend,Fin.addCases_right];exact more j

variable {c post : Config} {epoch : Epoch} {fb : Row} {x : Leaf}
    {q q' source h : Rows 6} {k i marker : ℕ} {t : Tier (k+1)}
    {m b : Fleet} {s v : Full} {u : Split.Log.Mem} {e : Fin 16→Word}

theorem progress_runs (entry : Entered c epoch fb q m k t x i s v post b q')
    (back : Returned c x k t (take v e) u)
    (root : epoch.tree.root=.live (k+1) t) (cached : Cached epoch.tree.extents (k+1) t)
    (logical : Packet.Current c epoch) (pos : 0<degree c.exponent)
    (info : Recovered c post epoch fb x k t marker u)
    (reg : Anchor.Free marker u.reg) (live : Anchor.Held marker u.heap)
    (w : Fin 2→Word) (free : Anchor.Free marker w) :
    ∃dst,progress.Runs (u.extend w) dst (5+total c x epoch.tree.fresh (k+1) t)
      (u.size+extra c x epoch.tree.fresh (k+1) t) ∧ Stopped c fb x epoch.tree.fresh marker dst (k+1) t := by
  obtain ⟨a,r,j,tail,private_,suspended,journal,sep,alive,first,path,head,stored⟩ := info.rows
  obtain ⟨_,_,popped⟩ := back.stack
  let z := bottom c x k t
  let y : Split.Log.Mem := ⟨u.reg,private_⟩
  have top : Registers c y z := ⟨popped.page,popped.arity,popped.degree,popped.right,popped.full⟩
  obtain ⟨mem,valid⟩ := bottom_valid (c:=c) x cached
  have earlier := older_node logical z.1 (by rw [root];exact mem)
  have dec : order c x 1 z=order c x (k+1) t := by
    rw [order_aim c x 1,order_aim c x (k+1),back.focus];rfl
  have load := (launch.sound 62 (launch_exec u w head)).1
  rw [popped.degree] at load
  have safe := (safe_call load (safe_extend (s:=u) reg free) live).1
  obtain ⟨dst,call,done⟩ := ascend_runs first top pos entry.continuation.tag valid earlier back.log dec
    entry.lessOrGreater path stored sep alive safe
  have both := Routine.seq_runs 62 load call
  exact ⟨dst,both.mono le_rfl (max_le (Nat.le_add_right ..) le_rfl),done⟩

theorem climb_runs (entry : Entered c epoch fb q m k t x i s v post b q')
    (degree_ : s.reg (NavigationRoute.port 26)=.scalar ((degree c.exponent:ℕ):ℝ))
    (root : epoch.tree.root=.live (k+1) t) (cached : Cached epoch.tree.extents (k+1) t)
    (logical : Packet.Current c epoch) (pos : 0<degree c.exponent)
    (unused : ¬c.active (epoch.tree.fresh+1))
    (prior_ : Preserves source q)
    (input : BucketMemory.Native.Historical.SideAt fb c.tag source i (.key (Key.named c.tag x)))
    (access : Accessible c fb source epoch.tree.fresh h x k t)
    (origin : Preserves h s.heap) (young : ∀i∈h.keys,i<marker) (alive : Anchor.Held marker v.heap)
    (reg : Anchor.Free marker v.reg) (e : Fin 16→Word) (extra_ : Anchor.Free marker e)
    (w : Fin 2→Word) (free : Anchor.Free marker w) :
    ∃dst,climb.Runs ((take v e).extend w) dst (33+total c x epoch.tree.fresh (k+1) t)
      (v.size+extra c x epoch.tree.fresh (k+1) t) ∧ Stopped c fb x epoch.tree.fresh marker dst (k+1) t := by
  obtain ⟨u,begin_,back⟩ := start_runs entry degree_ e
  have start_ : Anchor.Free marker (take v e).reg :=
    safe_extend (s:=small v) (fun j => reg (NavigationRoute.port j)) extra_
  obtain ⟨safe,live⟩ := safe_call begin_ start_ alive
  have info := recover entry back unused prior_ input access origin young alive
  obtain ⟨dst,call,done⟩ := progress_runs entry back root cached logical pos info safe live w free
  have both := Routine.seq_runs 62 (start.bank_runs w begin_) call
  have sz : u.size=v.size := congrArg (fun heap => heap.keys.card) back.heap
  exact ⟨dst,both.mono (by omega) (by rw [sz];omega),done⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Carry
