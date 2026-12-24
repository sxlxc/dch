module

public import DCH.Hull.ChartBucketPopulation
import Mathlib.Tactic

/-! Follow the saved actual owner after a line edit. A null owner skips
the repair. Otherwise test the resident counts and pay for evacuation,
reinsertion and reclamation out of the unsettled-line potential. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets
open PointerMachine HeapFrame IntervalTree Parametric
open BucketMemory.Native (Full FullCode repair repair_runs repairPeak)
open Merger.Physical.BridgeCode (assign)
open scoped Classical

def Config.price (c : Config) := 2*BucketMemory.Native.charge (c.exponent^4)

def Config.potential (c : Config) (m : Fleet) (epoch : Epoch) :=
  c.assets m + c.price*BucketMemory.bad c.heads epoch.db.links

def tidied (c : Config) (epoch : Epoch) (owner : Option ℕ) : Epoch :=
  {epoch with db := (BucketMemory.tidy baseHeap.toVerticalHeap c.point epoch.db owner).ret}

def Bounded (c : Config) (epoch : Epoch) :=
  ∀u,(epoch.db.heaps u).epoch.history≤c.exponent^4

def clearFlag : FullCode := assign (.clear 44)
def nullOwner := Comparison.equal (0 : Fin 45) 44
def tidy : Routine 45 6 := .seq 44 (clearFlag.code 44) (.branch nullOwner (.skip _ _) repair)

variable {c : Config} {m : Fleet} {epoch : Epoch}

private theorem repair_ready {h k : Rows 6} {u : ℕ} {b : Fleet}
    (old : At c h m epoch) (bound : Bounded c (tidied c epoch (some u)))
    (step : c.step h k m b (tidied c epoch (some u)).db) :
    At c k b (tidied c epoch (some u)) ∧ c.space k b ≤ c.space h m := by
  have facts := BucketMemory.repair_ok _ _ _ old.valid u
  have sub (i) : (tidied c epoch (some u)).db.links.actual.owner i≠none →
      epoch.db.links.actual.owner i≠none := by
    intro owned free
    have eq : (tidied c epoch (some u)).db.links.actual.owner i=_ := facts.2.2.1 i
    rw [eq,free] at owned
    simp at owned
  have ready : At c k b (tidied c epoch (some u)) :=
    old.after step facts.1 (fun i j hi hj eq => old.distinct i j (sub i hi) (sub j hj) eq)
      (fun i _ => bound i)
  exact ⟨ready,old.space_nonincreasing ready step sub⟩

def spare (c : Config) := 14*c.exponent^4+7

theorem tidy_runs (s : BucketMemory.Native.Full) (old : At c s.heap m epoch)
    (owner : Option ℕ) (registered : Registry.Native.Room c.registry owner)
    (ptr : s.reg 0=Registry.Native.page c.registry owner) (bound : Bounded c (tidied c epoch owner)) :
    let out := tidied c epoch owner
    ∃t b k,tidy.Runs s t k (c.space s.heap m+spare c) ∧ c.step s.heap t.heap m b out.db ∧
      At c t.heap b out ∧ c.space t.heap b≤c.space s.heap m ∧
      k+c.potential b out≤c.potential m epoch+91 := by
  let a := s.put 44 .nil
  have start := (clearFlag.sound 44 (s:=s) (t:=a) rfl).1
  have size : s.size≤c.space s.heap m := old.space
  cases owner with
  | none =>
    have yes : nullOwner.target a=some true := by
      simp [nullOwner,a,Comparison.target,Store.put,ptr,Registry.Native.page,Incidence.Native.ownerWord]
    have run := Routine.seq_runs 44 start (Routine.branch_runs (P:=Routine.skip _ _) (Q:=repair) yes (Routine.skip_runs a))
    refine ⟨a,m,3,run.mono le_rfl ?_,BucketMemory.Native.Transition.id old.joint old.aligned,old,le_rfl,?_⟩
    · change max s.size (max s.size s.size) ≤ _
      omega
    · change 3+c.potential m epoch≤c.potential m epoch+91
      omega
  | some u =>
    have head : c.active u := registered _ rfl
    have limit (j) : (BucketMemory.contents (tidied c epoch (some u)).db j).card≤c.exponent^4 := by
      have facts := (BucketMemory.repair_ok _ _ _ old.valid u).1.2.1 j
      exact facts.2.1.le.trans (((tidied c epoch (some u)).db.heaps j).epoch.subset.trans (bound j))
    have no : nullOwner.target a=some false := by
      simp [nullOwner,a,Comparison.target,Store.put,ptr,Registry.Native.page,Incidence.Native.ownerWord]
    obtain ⟨t,b,k,go,step,pay⟩ := repair_runs a old.joint old.aligned old.valid old.distinct
      head ptr (c.exponent^4) limit c.heads (Config.mem_heads.mpr head)
    have run := Routine.seq_runs 44 start (Routine.branch_runs (P:=Routine.skip _ _) no go)
    obtain ⟨ready,shrink⟩ := repair_ready old bound step
    refine ⟨t,b,k+3,run.mono (by change 1+1+(k+1)≤_;omega) ?_,step,ready,shrink,?_⟩
    · have pop : epoch.db.links.actual.count u≤c.exponent^4 :=
        (count_eq old.valid old.distinct u).symm.le.trans (old.count_le head)
      change max s.size (max s.size (repairPeak s _ _ _ _ _ _))≤_
      unfold repairPeak spare Config.space at *
      split <;> omega
    · change k+c.potential b (tidied c epoch (some u))≤c.potential m epoch+88 at pay
      omega

end DCH.Primal.Physical.ChartIndex.Buckets
