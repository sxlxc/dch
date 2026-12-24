module

public import DCH.Parametric.BucketCleanup
public import DCH.IntervalTree.LineRepair
import Mathlib.Tactic

/-! A pair of count reads implements the dirty test. The credit of
unsettled lines pays the complete native evacuation when the test succeeds. -/
@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BucketMemory.Native
open PointerMachine HeapFrame Parametric Incidence Merger.Physical.BridgeCode
open Registry.Native (Directory)
open scoped Classical

def counts : FullCode := ops [.read 0 0 1,.read 1 2 1,.read 0 2 2,.read 2 2 2,.assignment (.arithmetic .add 2 2 2)]
def dirty := Comparison.less (2 : Fin 45) 1
def repair : Routine 45 6 := .seq 42 (counts.code 42) (.branch dirty clean (.skip 45 6))
def charge (cap : ℕ) := relocateCost cap+196
def assets (cap : ℕ) (U D : Finset ℕ) (m : ℕ→ResidentFleet.Slot) (l : Registry.State) :=
  ResidentFleet.assets D m+2*charge cap*BucketMemory.bad U l

theorem counts_exec (s : Full) {c e l u} (old : Registry.Native.At c e s.heap l)
    (head : Ref.head u∈c.nodes.live) (ptr : s.reg 0=.ptr (c.nodes.address (.head u))) :
    ∃a,counts.exec s=some a ∧ a.heap=s.heap ∧ a.reg 0=s.reg 0 ∧ dirty.target a=some (decide (l.dirty u)) := by
  obtain ⟨r,rd,ports⟩ := old.descriptors _ head
  have act := old.lanes .actual _ head
  have fixed := old.lanes .settled _ head
  change s.heap.lookup (c.link .actual (.head u))=some _ at act
  change s.heap.lookup (c.link .settled (.head u))=some _ at fixed
  let a := (s.put 1 (.scalar (l.actual.count u))).put 2 (.scalar ((l.settled.count u : ℝ)+(l.settled.count u : ℝ)))
  have lk (k : Registry.Native.Lane) := ports k
  refine ⟨a,?_,rfl,rfl,?_⟩
  · simp [counts,ops,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,Store.put,ptr,rd,
      show r 0=_ from lk .actual,show r 2=_ from lk .settled,act,fixed,Incidence.Native.values,Incidence.Native.aux,Registry.Native.Lane.get,a]
  · simp [dirty,Comparison.target,a,Store.put,Registry.State.dirty,two_mul,←Nat.cast_add]

theorem bad_clear {hp : VerticalHeap H cost} {point db} (valid : Valid hp point db) (U : Finset ℕ) {u} (here : u∈U) :
    BucketMemory.bad U (BucketMemory.clean hp point db u).ret.links+(Registry.extra db.links u).card=BucketMemory.bad U db.links := by
  let z := (BucketMemory.clean hp point db u).ret
  have eq := Finset.sum_congr (s₁:=U.erase u) rfl (fun j hj => congrArg Finset.card
    ((clean_population hp point db valid u j).1.trans (ite_eq_right (Finset.mem_erase.mp hj).1)))
  have a := Finset.sum_erase_add U (fun j => (Registry.extra db.links j).card) here
  have b := Finset.sum_erase_add U (fun j => (Registry.extra z.links j).card) here
  have empty_ : Registry.extra z.links u=∅ := (clean_population hp point db valid u u).1.trans (ite_eq_left rfl)
  rw [empty_,Finset.card_empty,Nat.add_zero] at b
  change (∑j∈U, (Registry.extra z.links j).card)+_=_
  change (∑j∈U.erase u,(Registry.extra z.links j).card)=_ at eq
  unfold BucketMemory.bad;omega

def repairPeak (s : Full) (c : Directory) (D : Finset ℕ) (m : ℕ→ResidentFleet.Slot) (l : Registry.State) (u cap : ℕ) :=
  if l.dirty u then overhead s.heap c D m+capacity D m+8*l.actual.count u+7+6*cap else s.size

theorem repair_runs (s : Full) {hp : VerticalHeap H cost} {c e D page point db m u}
    (old : Joint c e D page point s.heap db.links m) (align : Aligned c page m db) (valid : Valid hp point db)
    (distinct : Distinct point db) (head : Ref.head u∈c.nodes.live) (ptr : s.reg 0=.ptr (c.nodes.address (.head u)))
    (cap : ℕ) (limit : ∀j,(contents (BucketMemory.repair hp point db u).ret j).card≤cap) (U : Finset ℕ) (here : u∈U) :
    ∃t b k,repair.Runs s t k (repairPeak s c D m db.links u cap) ∧
      Transition c e D page point s.heap t.heap m b (BucketMemory.repair hp point db u).ret ∧
      k+assets cap U D b (BucketMemory.repair hp point db u).ret.links≤assets cap U D m db.links+88 := by
  obtain ⟨a,ev,heap,reg,test⟩ := counts_exec s old.registry head ptr
  have initial := (counts.sound 42 ev).1
  have size : a.size=s.size := congrArg (fun h => h.keys.card) heap
  by_cases active : db.links.dirty u
  · have eq : (BucketMemory.repair hp point db u).ret=(BucketMemory.clean hp point db u).ret := by simp [BucketMemory.repair,active]
    rw [eq] at limit ⊢
    obtain ⟨t,b,k,run,done_,paid⟩ := clean_runs a (heap ▸ old) align valid distinct head (reg.trans ptr) cap limit
    have yes : dirty.target a=some true := by simpa [active] using test
    have full := Routine.seq_runs 42 initial (Routine.branch_runs (Q:=Routine.skip 45 6) yes run)
    have start : s.size≤overhead a.heap c D m+capacity D m+8*db.links.actual.count u+7+6*cap := size ▸ run.input_size
    have restore := bad_clear valid U here
    have pop := Registry.populations valid.1 u
    have enrolled : db.links.actual.count u≤2*(Registry.extra db.links u).card := by unfold Registry.State.dirty at active;omega
    have enough := Nat.mul_le_mul_right (charge cap) enrolled
    have delta := congrArg (2*charge cap*·) restore
    refine ⟨t,b,k+12,full.mono (by change 10+1+(k+1)≤_;omega) (by
      simp only [repairPeak,active,ite_true,heap,size] at *;omega),heap ▸ done_,?_⟩
    unfold assets;change k+ResidentFleet.assets D b≤ResidentFleet.assets D m+db.links.actual.count u*charge cap+76 at paid
    simp only [Nat.mul_add] at delta
    nlinarith only [delta,enough,paid]
  · have eq : (BucketMemory.repair hp point db u).ret=db := by simp [BucketMemory.repair,active]
    have no : dirty.target a=some false := by simpa [active] using test
    have full := Routine.seq_runs 42 initial (Routine.branch_runs (P:=clean) no (Routine.skip_runs a))
    rw [eq];exact ⟨a,m,12,full.mono (by decide) (by simp [repairPeak,active,size]),(by rw [heap];exact Transition.id old align),by omega⟩

end DCH.IntervalTree.BucketMemory.Native
