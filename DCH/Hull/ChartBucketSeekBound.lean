module

public import DCH.Hull.ChartBucketSeekSymbolCost
import Mathlib.Tactic

/-! A direct bound for the single positive-height routine. Its cost
includes the key comparisons, allocated return path, leaf enrollment,
child walk, disposal of old routing rows and both routing rebuilds.
Equality returns instead with every temporary row reclaimed. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open BucketMemory.Native.Historical (SideAt)
open scoped Classical
local notation "p" => NavigationRoute.port

def budget (N M : ℕ) (c : Config) (epoch : Epoch) (x : Leaf) :=
  (factor N+31000)*keyTime c epoch x+base+M+25500
def space (s : Full) (c : Config) (epoch : Epoch) (x : Leaf) :=
  s.size+44+31*keyTime c epoch x

variable {c : Config} {epoch : Epoch} {fb : Row} {x : Leaf} {q : Rows 6} {m : Fleet}
    {i k N M : ℕ} {t : Sentinels.Symbolic.Tree (k+1)} {w : Word}

theorem charge {s : Full} {e dst time peak} (N M : ℕ)
    (root : epoch.tree.root=.live (k+1) t) (cached : Cached epoch.tree.extents (k+1) t)
    (done : Finished c epoch fb m q w x k t i s e dst time peak) :
    searchTime N M c x (k+1) t+1+time≤budget N M c epoch x ∧
    max (s.size+12+count c x (k+1) t) peak≤space s c epoch x := by
  have price_ := expense_le (c:=c) N x root
  have len := count_le (c:=c) x root
  unfold searchTime price budget space
  rw [Nat.add_mul (factor N)]
  rcases done with ⟨_,_,_,_,_,rfl,rfl⟩|⟨v,post,b,q',duration,room,entry,pass,rfl⟩
  · omega
  · obtain ⟨u,a,r,fs,work,peak,back,ready,_,repaired,rfl,rfl⟩ := pass.first
    have valid := (bottom_valid (c:=c) x cached).2
    obtain ⟨bill,mem⟩ := repair_price valid ready repaired
    have used := entries_le root entry.lessOrGreater (order c x (k+1) t)
    rw [show (entries _ _ _ _ _).length=_ from ready.length] at used
    have size : u.size=v.size := congrArg (fun h => h.keys.card) back.heap
    rw [show (take v e).size=v.size from rfl]
    omega

theorem bounded_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (s : Full) (e : Fin 16→Word) (old : Archive c s.heap m epoch q fb)
    (ready : Stream.Stable c s.heap m epoch fb w) (root : epoch.tree.root=.live (k+1) t)
    (cached : Cached epoch.tree.extents (k+1) t) (term : Terms c s.heap fb (k+1) t)
    {source : Rows 6} (prior_ : BucketMemory.Native.Historical.Preserves source q)
    (editable : Editable c s.heap source fb k t) (unused : ¬c.active (epoch.tree.fresh+1))
    (logical : Packet.Current c epoch) (large : 256≤c.exponent)
    (x : Leaf) (input : SideAt fb c.tag source i (.key (Key.named c.tag x)))
    (query : s.reg (p 22)=.ptr i) (atNode : s.reg (p 20)=c.root) (side : s.reg (p 21)=w)
    (degree_ : s.reg (p 26)=.scalar ((degree c.exponent:ℕ):ℝ)) :
    ∃dst,routine.Runs (s.extend e) dst (budget N M c epoch x) (space s c epoch x) ∧
      ∃time peak,Finished c epoch fb m q w x k t i s e dst time peak := by
  obtain ⟨dst,time,peak,call,out⟩ := run limit compareTime s e old ready root cached term prior_ editable
    unused logical large x input query atNode side degree_
  obtain ⟨bill,cap⟩ := charge N M root cached out
  exact ⟨dst,call.mono bill cap,time,peak,out⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up
