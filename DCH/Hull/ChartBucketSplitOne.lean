module

public import DCH.Hull.ChartBucketSplitOutcome
import Mathlib.Tactic

/-! Execute one complete split from its recorded page and separator.
Charge the two incidence traversals to the canonical population before
the split, using the half-settled invariant for the actual residents. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Split
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys hiding Event
open BucketMemory.Native (LinksChange clean clean_runs charge)
open BucketMemory.Native.Historical (gather lift lift_runs returned archive archive_kept)
open Merger.Physical.BridgeCode (Script Atom ops)
open scoped Classical
local notation "pin" => NavigationRoute.port

def readHead : Code := ops [.read (pin 20) 0 (pin 0),.read (pin 0) 4 (pin 0)]
def evacuate : Program := lift clean (by decide)
def program : Program := .seq (pin 46) (readHead.code (pin 46)) (.seq (pin 46) homes
  (.seq (pin 46) (readHead.code (pin 46)) evacuate))

def price (N : ℕ) (c : Config) (n : ℕ) :=
  homesCost N n+87+2*n*charge (c.exponent^4)

variable {c : Config} {q : Rows 6} {fb : Row} {m : Fleet} {epoch : Epoch} {a : ℕ} {ev : Event}

theorem readHead_runs (s : Full) (event : Stored c s.heap fb ev a) (arg : s.reg (pin 20)=.ptr a) :
    ∃t,(readHead.code (pin 46)).Runs s t 4 s.size ∧ t.heap=s.heap ∧
      t.reg (pin 20)=.ptr a ∧ t.reg (pin 0)=.ptr (c.registry.nodes.address (.head ev.old)) := by
  obtain ⟨row,sep,rd,page,_⟩ := event.record
  obtain ⟨_,base,rd',link⟩ := event.heads ev.old List.mem_cons_self
  let t := s.put (pin 0) (.ptr (c.registry.nodes.address (.head ev.old)))
  have read := archive_kept _ _ _ _ rd
  have cell := archive_kept _ _ _ _ rd'
  change row 0=.ptr (c.page ev.old) at page
  have exec : readHead.exec s=some t := by
    simp [readHead,ops,Script.exec,Atom.exec,arg,read,page,cell,link,t,Store.put]
  exact ⟨t,(readHead.sound (pin 46) exec).1,rfl,by simpa [t,Store.put,NavigationRoute.port] using arg,
    by simp [t,Store.put]⟩

theorem program_runs {N : ℕ} (limit : NavigationCompare.clock=N)
    (s : Full) (old : Archive c s.heap m epoch q fb) (event : Stored c s.heap fb ev a)
    (arg : s.reg (pin 20)=.ptr a) (population : epoch.db.links.canonical.count ev.old≤c.exponent^4)
    (bound : Bounded c (result c epoch ev)) :
    let next := result c epoch ev
    ∃t b k,program.Runs s t k (c.space s.heap m+spare c) ∧ c.step s.heap t.heap m b next.db ∧
      Archive c t.heap b next q fb ∧ c.space t.heap b≤c.space s.heap m ∧
      k+c.potential b next≤c.potential m epoch+price N c (epoch.db.links.canonical.count ev.old) := by
  obtain ⟨u,read,heap,ep,head⟩ := readHead_runs s event arg
  have old' : Archive c u.heap m epoch q fb := heap ▸ old
  have event' : Stored c u.heap fb ev a := heap ▸ event
  obtain ⟨v,go,moved,eq,kept⟩ := homes_runs limit u old' event' head ep
  have saved : Stored c v.heap fb ev a := by unfold Stored;rw [kept];exact event'
  obtain ⟨w,read',heap',_,ptr⟩ := readHead_runs v saved eq
  let f := (show 45≤47 by decide)
  have active : c.active ev.old := (event.heads ev.old List.mem_cons_self).1
  have start : c.step s.heap w.heap m m (classified c epoch ev).db := by rw [heap',←heap];exact moved
  obtain ⟨valid,distinct,actual⟩ := classified_valid old.index ev
  have pre := facts old.index ev
  have room (j) : (BucketMemory.contents (result c epoch ev).db j).card≤c.exponent^4 :=
    (pre.valid.2.1 j).2.1.le.trans (((result c epoch ev).db.heaps j).epoch.subset.trans (bound j))
  obtain ⟨x,b,k,run,step,pay⟩ := clean_runs (gather f w) start.joint start.aligned valid distinct active ptr
    (c.exponent^4) room
  let t := returned f w x
  have all_ := Routine.seq_runs (pin 46) read (Routine.seq_runs (pin 46) go
    (Routine.seq_runs (pin 46) read' (lift_runs clean w run)))
  have final_ : c.step s.heap t.heap m b (result c epoch ev).db := start.trans step
  obtain ⟨ready,shrink⟩ := restore old bound final_
  let n := epoch.db.links.canonical.count ev.old
  have count : epoch.db.links.actual.count ev.old≤c.exponent^4 :=
    (count_eq old.index.valid old.index.distinct ev.old).symm.le.trans (old.index.count_le active)
  have size : s.size≤c.space s.heap m := old.index.space
  have su : u.size=s.size := congrArg (fun h => h.keys.card) heap
  have sv : v.size≤u.size+n := go.output_size
  have same : c.space w.heap m=c.space s.heap m := by rw [Config.space,Config.space,start.overhead_eq]
  refine ⟨t,b,k+homesCost N n+11,all_.mono ?_ ?_,final_,ready,shrink,?_⟩
  · change 4+1+(homesCost N n+1+(4+1+k))≤_
    omega
  · change max s.size (max (u.size+n) (max v.size (c.space w.heap m+8*((classified c epoch ev).db.links.actual.count ev.old)+7+6*c.exponent^4)))≤_
    rw [actual,same]
    unfold spare n at *
    omega
  · have dense := (Maintenance.counts_bound old.index.valid ev.old (old.dense _)).2
    have pop := Nat.mul_le_mul_right (charge (c.exponent^4)) dense
    have less := Nat.mul_le_mul_left c.price pre.bad
    change k+c.assets b≤c.assets m+(classified c epoch ev).db.links.actual.count ev.old*charge (c.exponent^4)+76 at pay
    rw [actual] at pay
    unfold Config.potential price n at *
    omega

end DCH.Primal.Physical.ChartIndex.Buckets.Split
