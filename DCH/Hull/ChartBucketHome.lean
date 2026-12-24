module

public import DCH.Hull.ChartBucketAdjust
public import DCH.Hull.ChartBucketTidy
import Mathlib.Tactic

/-! After adjustment, fix the canonical and settled incidences. The
saved actual owner is the only resident whose density must be tested. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets
open PointerMachine HeapFrame IntervalTree
open BucketMemory.Native (LinksChange)
open BucketMemory.Native.Historical (gather lift lift_runs returned_out)
open Merger.Physical.BridgeCode (assign)
open IntervalTree.Sentinels.Symbolic.RecordKeys (NavigationRoute.port)
open scoped Classical
local notation "pin" => IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationRoute.port

def home (epoch : Epoch) (i : ℕ) (dest : Option ℕ) : Epoch :=
  {epoch with db := (BucketMemory.editHome epoch.db i dest).ret}

def canonical : Program := lift (Registry.Native.edit .canonical) (by decide)
def ownerArg : Code := assign (.copy (pin 44) (pin 0))
def finish : Program := .seq (pin 46) canonical
  (.seq (pin 46) (ownerArg.code (pin 46)) (lift tidy (by decide)))

variable {c : Config} {m : Fleet} {epoch : Epoch} {i : ℕ}

theorem home_runs (s : Full) (old : At c s.heap m epoch) (line : c.line i)
    (dest : Option ℕ) (room : Registry.Native.Room c.registry dest)
    (ptr : s.reg (pin 0)=.ptr (c.registry.nodes.address (.line i)))
    (target : s.reg (pin 1)=Registry.Native.page c.registry dest) :
    ∃t,canonical.Runs s t 135 s.size ∧ c.step s.heap t.heap m m (home epoch i dest).db ∧
      At c t.heap m (home epoch i dest) ∧ c.space t.heap m=c.space s.heap m ∧
      t.reg (pin 44)=s.reg (pin 44) := by
  let fit : 14≤47 := by decide
  obtain ⟨v,go,reg_,keys,rows,_⟩ := Registry.Native.edit_runs (s:=gather fit s) .canonical
    old.joint.registry line dest room ptr target
  have change : LinksChange c.registry c.extra s.heap v.heap (home epoch i dest).db.links :=
    ⟨reg_,old.joint.closed.edit old.joint.registry .canonical line dest room,keys,rows⟩
  have step : c.step s.heap v.heap m m (home epoch i dest).db :=
    change.transition old.joint old.aligned
  have facts := BucketMemory.editHome_ok _ _ _ old.valid i dest
  have unique : BucketMemory.Distinct c.point (home epoch i dest).db := by
    unfold BucketMemory.Distinct
    rw [show (home epoch i dest).db.links.actual=_ from facts.2.1]
    exact old.distinct
  exact ⟨_,lift_runs _ s go,step,old.after step facts.1 unique old.bound,
    congrArg (·+BucketMemory.Native.capacity c.pages m) step.overhead_eq,
    returned_out fit s v 44 (by decide)⟩

theorem finish_runs (s : Full) (old : At c s.heap m epoch) (line : c.line i)
    (dest owner : Option ℕ) (room : Registry.Native.Room c.registry dest)
    (registered : Registry.Native.Room c.registry owner)
    (ptr : s.reg (pin 0)=.ptr (c.registry.nodes.address (.line i)))
    (target : s.reg (pin 1)=Registry.Native.page c.registry dest)
    (saved : s.reg (pin 44)=Registry.Native.page c.registry owner)
    (bound : Bounded c (tidied c (home epoch i dest) owner)) :
    let mid := home epoch i dest
    let out := tidied c mid owner
    ∃t b k,finish.Runs s t k (c.space s.heap m+spare c) ∧ c.step s.heap t.heap m b out.db ∧
      At c t.heap b out ∧ c.space t.heap b≤c.space s.heap m ∧
      k+c.potential b out≤c.potential m mid+230 := by
  obtain ⟨a,start,first,ready,size,keep⟩ := home_runs s old line dest room ptr target
  let y := a.put (pin 0) (a.reg (pin 44))
  have prep := (ownerArg.sound (pin 46) (s:=a) (t:=y) rfl).1
  let fit : 45≤47 := by decide
  have p : (gather fit y).reg 0=Registry.Native.page c.registry owner :=
    (show y.reg (pin 0)=a.reg (pin 44) by simp [y,Store.put]).trans (keep.trans saved)
  obtain ⟨v,b,k,go,step,done,shrink,pay⟩ := tidy_runs (gather fit y) ready owner registered p bound
  have run := Routine.seq_runs (pin 46) start (Routine.seq_runs (pin 46) prep (lift_runs _ y go))
  have sz : a.size≤c.space s.heap m := ready.space.trans_eq size
  have orig : s.size≤c.space s.heap m := old.space
  refine ⟨_,b,k+138,run.mono (by change 135+1+(1+1+k)≤_;omega) ?_,
    first.trans step,done,shrink.trans_eq size,?_⟩
  · change max s.size (max a.size (c.space a.heap m+spare c))≤_
    omega
  · omega

end DCH.Primal.Physical.ChartIndex.Buckets
