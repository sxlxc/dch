module

public import DCH.Hull.ChartBucketFit
import Mathlib.Tactic

/-! Dispatch after reading the old owner. An unassigned line is placed
directly. For an assigned line the two extent comparisons select either
the existing resident or a physical relocation. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets
open PointerMachine HeapFrame IntervalTree
open IntervalTree.Sentinels.Symbolic.RecordKeys
open BucketMemory.Native (route UniqueAt)
open BucketMemory.Native.Historical (lift gather lift_runs)
open Merger.Physical.BridgeCode (Script assign)
open scoped Classical
local notation "pin" => NavigationRoute.port

inductive Change
  | unchanged
  | insert (dest : ℕ)
  | transfer (owner dest : ℕ)

def Change.output (c : Config) (epoch : Epoch) (i : ℕ) : Change → Epoch
  | .unchanged => epoch
  | .insert v => placed c epoch i v
  | .transfer _ v => moved c epoch i v

def Change.allowance (c : Config) (epoch : Epoch) (i : ℕ) : Change → ℕ
  | .unchanged => 0
  | .insert v => fee false (count epoch v)
  | .transfer u v => moveFee c epoch i u v

def Change.reserve (c : Config) (epoch : Epoch) (i : ℕ) : Change → ℕ
  | .unchanged => 0
  | .insert v => extra (count epoch v)
  | .transfer u v => max (extra (count epoch u)) (extra (count (removed c epoch i) v))

def decideChange (c : Config) (epoch : Epoch) (z : Placement) : Option ℕ → Change
  | none => .insert z.node
  | some u => if fits c epoch u z then .unchanged else .transfer u z.node

def Enabled (c : Config) (epoch : Epoch) (i : ℕ) (z : Placement) (h : Rows 6)
    (low high : Word) : Option ℕ → Prop
  | none => UniqueAt c.point epoch.db i ∧ (epoch.db.heaps z.node).epoch.history+1≤c.exponent^4
  | some u => Extent c epoch u z h low high ∧
      (fits c epoch u z=false → ((removed c epoch i).db.heaps z.node).epoch.history+1≤c.exponent^4)

def emptyPtr := Comparison.equal (pin 1) (pin 46)
def restoreTarget : Code := assign (.copy (pin 41) (pin 1))
def placeCode := lift (route false) (by decide)
def moveCode := lift move (by decide)
def insertCode : Program := .seq (pin 46) (restoreTarget.code (pin 46)) placeCode
def assignedCode : Program :=
  .seq (pin 46) checkExtent (.branch same (.skip _ _) moveCode)
def dispatch : Program := .branch emptyPtr insertCode assignedCode

variable {c : Config} {m : Fleet} {epoch : Epoch} {i : ℕ}

private theorem insert_runs (s : Full) (before : At c s.heap m epoch)
    (line : c.line i) (z : Placement) (dest : c.active z.node)
    (fresh : epoch.db.links.actual.owner i=none)
    (ok : Enabled c epoch i z s.heap (s.reg (pin 42)) (s.reg (pin 43)) none)
    (ptr : s.reg (pin 0)=.ptr (c.registry.nodes.address (.line i)))
    (target : s.reg (pin 41)=.ptr (c.registry.nodes.address (.head z.node))) :
    ∃ t b k,Executed c s t m b insertCode (placed c epoch i z.node) k
        (c.space s.heap m + extra (count epoch z.node)) (fee false (count epoch z.node)+2) 7 := by
  let a := s.put (pin 1) (s.reg (pin 41))
  have prep := (restoreTarget.sound (pin 46) (s:=s) (t:=a) rfl).1
  have first : a.reg (pin 0)=s.reg (pin 0) := by simp [a,Store.put]
  have second : a.reg (pin 1)=s.reg (pin 41) := by simp [a,Store.put]
  let fit : 39≤47 := by decide
  have entry : (gather fit a).reg 1=a.reg (pin 1) := rfl
  obtain ⟨t,b,k,go⟩ := place (gather fit a) before line dest fresh ok.1 ok.2
    (first.trans ptr) (entry.trans (second.trans target))
  have run := Routine.seq_runs (pin 46) prep (lift_runs _ a go.run)
  have sz : s.size≤c.space s.heap m := before.space
  refine ⟨_,b,1+1+k,run.mono le_rfl ?_,go.transition,go.ready,go.space,?_⟩
  · change max s.size (s.size+_)≤_
    omega
  · have := go.paid;omega

private theorem fit_price (n a : ℕ) : 2*n+34+1+(0+1)+a ≤ a+(2*n+36) := by omega
private theorem move_price (n : ℕ) {a b k f : ℕ} (ok : k+b ≤ a+f) :
    2*n+34+1+(k+1)+b ≤ a+(2*n+36+f) := by omega

private theorem assigned_runs {N : ℕ} (bound : NavigationCompare.clock≤N) (s : Full) (before : At c s.heap m epoch)
    (line : c.line i) (z : Placement) (dest : c.active z.node) {u}
    (own : epoch.db.links.actual.owner i=some u)
    (ok : Enabled c epoch i z s.heap (s.reg (pin 42)) (s.reg (pin 43)) (some u))
    (ptr : s.reg (pin 0)=.ptr (c.registry.nodes.address (.line i)))
    (owner : s.reg (pin 1)=.ptr (c.registry.nodes.address (.head u)))
    (target : s.reg (pin 41)=.ptr (c.registry.nodes.address (.head z.node)))
    (null : s.reg (pin 46)=.nil) :
    let effect := decideChange c epoch z (some u)
    ∃ t b k,Executed c s t m b assignedCode (effect.output c epoch i) k
      (c.space s.heap m + effect.reserve c epoch i)
      (2*N+36+effect.allowance c epoch i) 7 := by
  obtain ⟨a,clock,heap,line_,target_,test⟩ := checkExtent_runs s ok.1 owner null
  have check := clock.mono (Nat.add_le_add_right (Nat.mul_le_mul_left 2 bound) 34) le_rfl
  have sz : s.size≤c.space s.heap m := before.space
  have asz : a.size=s.size := congrArg (fun h : Rows 6 => h.keys.card) heap
  dsimp only [decideChange]
  cases fit : fits c epoch u z with
  | true =>
    rw [fit] at test
    have branch := Routine.branch_runs (Q:=moveCode) (P:=Routine.skip _ _) test (Routine.skip_runs a)
    have run := Routine.seq_runs (pin 46) check branch
    have id := BucketMemory.Native.Transition.id before.joint before.aligned
    simp only [ite_true,Change.output,Change.allowance,Change.reserve,Nat.add_zero]
    refine ⟨a,m,_,run.mono le_rfl ?_,heap ▸ id,heap ▸ before,?_,?_⟩
    · omega
    · rw [heap];omega
    · exact fit_price _ _
  | false =>
    rw [fit] at test
    have live : At c a.heap m epoch := heap ▸ before
    obtain ⟨t,b,k,go⟩ := move_runs (gather (n:=41) (by decide) a) live line own dest (ok.2 fit)
      (line_.trans ptr) (target_.trans target)
    have branch := Routine.branch_runs (Q:=moveCode) (P:=Routine.skip _ _) test (lift_runs _ a go.run)
    have run := Routine.seq_runs (pin 46) check branch
    simp only [Bool.false_eq_true,ite_false,Change.output,Change.allowance,Change.reserve]
    have cap : c.space a.heap m=c.space s.heap m := by rw [heap]
    have step : c.step a.heap t.heap m b (moved c epoch i z.node).db := go.transition
    have growth : c.space t.heap b≤c.space a.heap m+7 := go.space
    rw [heap] at step growth
    refine ⟨_,b,_,run.mono le_rfl ?_,step,go.ready,growth,?_⟩
    · change max s.size (max a.size (c.space a.heap m + _))≤_
      rw [cap]
      omega
    · exact move_price _ go.paid

theorem dispatch_runs {N : ℕ} (bound : NavigationCompare.clock≤N) (s : Full) (before : At c s.heap m epoch)
    (line : c.line i) (z : Placement) (dest : c.active z.node)
    (ok : Enabled c epoch i z s.heap (s.reg (pin 42)) (s.reg (pin 43)) (epoch.db.links.actual.owner i))
    (ptr : s.reg (pin 0)=.ptr (c.registry.nodes.address (.line i)))
    (owner : s.reg (pin 1)=Registry.Native.page c.registry (epoch.db.links.actual.owner i))
    (target : s.reg (pin 41)=.ptr (c.registry.nodes.address (.head z.node)))
    (null : s.reg (pin 46)=.nil) :
    let effect := decideChange c epoch z (epoch.db.links.actual.owner i)
    ∃ t b k,Executed c s t m b dispatch (effect.output c epoch i) k
      (c.space s.heap m + effect.reserve c epoch i)
      (2*N+37+effect.allowance c epoch i) 7 := by
  have sz : s.size≤c.space s.heap m := before.space
  cases own : epoch.db.links.actual.owner i with
  | none =>
    rw [own] at ok owner
    change s.reg (pin 1)=.nil at owner
    have yes : emptyPtr.target s=some true := by simp [emptyPtr,Comparison.target,owner,null]
    obtain ⟨t,b,k,go⟩ := insert_runs s before line z dest own ok ptr target
    have run := Routine.branch_runs (P:=insertCode) (Q:=assignedCode) yes go.run
    refine ⟨t,b,_,run.mono le_rfl (max_le (sz.trans (Nat.le_add_right _ _)) le_rfl),
      go.transition,go.ready,go.space,?_⟩
    dsimp only [decideChange,Change.allowance]
    have := go.paid;omega
  | some u =>
    rw [own] at ok owner
    change s.reg (pin 1)=.ptr (c.registry.nodes.address (.head u)) at owner
    have no : emptyPtr.target s=some false := by simp [emptyPtr,Comparison.target,owner,null]
    obtain ⟨t,b,k,go⟩ := assigned_runs bound s before line z dest own ok ptr owner target null
    have run := Routine.branch_runs (P:=insertCode) (Q:=assignedCode) no go.run
    refine ⟨t,b,_,run.mono le_rfl (max_le (sz.trans (Nat.le_add_right _ _)) le_rfl),
      go.transition,go.ready,go.space,?_⟩
    have := go.paid;omega

end DCH.Primal.Physical.ChartIndex.Buckets
