module

public import DCH.Hull.ChartBucketDispatch
import Mathlib.Tactic

/-! The complete physical adjustment call at a registered line. The
controller reads the old owner itself, tests both extent inequalities and
performs the corresponding native edits. Neither the chosen branch nor
the old owner's address is part of its executable input. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets
open PointerMachine HeapFrame IntervalTree Parametric
open IntervalTree.Sentinels.Symbolic.RecordKeys
open BucketMemory.Native (ownerRead ownerRead_runs)
open BucketMemory.Native.Historical (lift gather lift_runs returned returned_in returned_out)
open Merger.Physical.BridgeCode (Script Atom ops)
open scoped Classical
local notation "pin" => NavigationRoute.port

def prepare : Code := ops [.assignment (.copy (pin 1) (pin 41)),
  .assignment (.copy (pin 2) (pin 42)),.assignment (.copy (pin 3) (pin 43)),.assignment (.clear (pin 46))]

def ownerCode : Program := lift (ownerRead .actual) (by decide)
def assigned : Program := .seq (pin 46) ownerCode dispatch
def adjust : Program := .seq (pin 46) (prepare.code (pin 46)) (.branch emptyPtr (.skip _ _) assigned)

def Inputs (c : Config) (epoch : Epoch) (i : ℕ) (s : Full) : Option Placement → Prop
  | none => s.reg (pin 1)=.nil
  | some z => s.reg (pin 1)=.ptr (c.registry.nodes.address (.head z.node)) ∧ c.active z.node ∧
      Enabled c epoch i z s.heap (s.reg (pin 2)) (s.reg (pin 3)) (epoch.db.links.actual.owner i)

def effect (c : Config) (epoch : Epoch) (i : ℕ) : Option Placement → Change
  | none => .unchanged
  | some z => decideChange c epoch z (epoch.db.links.actual.owner i)

def adjusted (c : Config) (epoch : Epoch) (i : ℕ) (d : Option Placement) : Epoch :=
  {epoch with db := (IntervalTree.Sentinels.Symbolic.RecordKeys.adjust baseHeap.toVerticalHeap c.point
    (State.named c.tag epoch.tree) epoch.db i d).ret.data}

theorem effect_output (c : Config) (epoch : Epoch) (i : ℕ) (d : Option Placement) :
    (effect c epoch i d).output c epoch i=adjusted c epoch i d := by
  cases d with
  | none => rfl
  | some z =>
    simp only [effect,adjusted,IntervalTree.Sentinels.Symbolic.RecordKeys.adjust,State.named]
    cases epoch.db.links.actual.owner i with
    | none => rfl
    | some u =>
      simp only [decideChange,fits]
      by_cases h : ((Site.named c.tag (epoch.tree.extents u)).fits z.lo z.hi).ret=true
      · simp only [h, ↓reduceIte];rfl
      · simp only [h];rfl

variable {c : Config} {m : Fleet} {epoch : Epoch} {i : ℕ}

private theorem owner_runs (s : Full) (old : At c s.heap m epoch) (line : c.line i)
    (ptr : s.reg (pin 0)=.ptr (c.registry.nodes.address (.line i))) :
    ∃t,ownerCode.Runs s t 14 s.size ∧ t.heap=s.heap ∧
      t.reg (pin 0)=s.reg (pin 0) ∧
      t.reg (pin 1)=Registry.Native.page c.registry (epoch.db.links.actual.owner i) ∧
      ∀j : Fin 47,39≤j.val → t.reg (pin j)=s.reg (pin j) := by
  let fit : 39≤47 := by decide
  obtain ⟨v,run,heap,kept,dest⟩ :=
    ownerRead_runs (gather fit s) old.joint.registry line .actual ptr
  exact ⟨_,lift_runs _ s run,heap,(returned_in fit s v 0).trans kept,
    (returned_in fit s v 1).trans dest,returned_out fit s v⟩

private theorem ready_runs {N : ℕ} (bound : NavigationCompare.clock≤N)
    (s : Full) (old : At c s.heap m epoch) (line : c.line i)
    (ptr : s.reg (pin 0)=.ptr (c.registry.nodes.address (.line i)))
    (z : Placement) (dest : c.active z.node)
    (target : s.reg (pin 41)=.ptr (c.registry.nodes.address (.head z.node)))
    (ok : Enabled c epoch i z s.heap (s.reg (pin 42)) (s.reg (pin 43)) (epoch.db.links.actual.owner i))
    (null : s.reg (pin 46)=.nil) :
    let act := decideChange c epoch z (epoch.db.links.actual.owner i)
    ∃ t b k,Executed c s t m b assigned (act.output c epoch i) k
      (c.space s.heap m + act.reserve c epoch i) (2*N+52+act.allowance c epoch i) 7 := by
  obtain ⟨a,read,heap,line_,owner,keep⟩ := owner_runs s old line ptr
  have high : Enabled c epoch i z a.heap (a.reg (pin 42)) (a.reg (pin 43)) (epoch.db.links.actual.owner i) := by
    rw [heap,keep 42 (by decide),keep 43 (by decide)]
    exact ok
  obtain ⟨t,b,k,go⟩ := dispatch_runs bound a (show At c a.heap m epoch from heap ▸ old) line z dest high
    (line_.trans ptr) owner ((keep 41 (by decide)).trans target) ((keep 46 (by decide)).trans null)
  have run := Routine.seq_runs (pin 46) read go.run
  have tr := go.transition
  have grow := go.space
  rw [heap] at tr grow
  have sz : s.size ≤ c.space s.heap m := old.space
  refine ⟨t,b,_,run.mono le_rfl ?_,tr,go.ready,grow,?_⟩
  · rw [heap];exact max_le (sz.trans (Nat.le_add_right _ _)) le_rfl
  · have := go.paid;omega

private def prepared (s : Full) := (((s.put (pin 41) (s.reg (pin 1))).put
  (pin 42) (s.reg (pin 2))).put (pin 43) (s.reg (pin 3))).put (pin 46) .nil

private theorem prep_runs (s : Full) :
    let a := prepared s
    (prepare.code (pin 46)).Runs s a 8 s.size ∧
      a.reg (pin 0)=s.reg (pin 0) ∧ a.reg (pin 1)=s.reg (pin 1) ∧ a.reg (pin 41)=s.reg (pin 1) ∧
      a.reg (pin 42)=s.reg (pin 2) ∧ a.reg (pin 43)=s.reg (pin 3) ∧ a.reg (pin 46)=.nil := by
  have ev : prepare.exec s=some (prepared s) := by
    simp [prepare,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,prepared]
  exact ⟨(prepare.sound (pin 46) ev).1,by simp [prepared,Store.put]⟩

/-- Implements `RecordKeys.adjust` on physical pointers. The two possible
tree edits share one credit account. One insertion adds at most seven
persistent rows to the maintained space bound. -/
theorem adjust_runs {N : ℕ} (bound : NavigationCompare.clock≤N)
    (s : Full) (old : At c s.heap m epoch) (line : c.line i)
    (ptr : s.reg (pin 0)=.ptr (c.registry.nodes.address (.line i)))
    (d : Option Placement) (ok : Inputs c epoch i s d) :
    let act := effect c epoch i d
    ∃ t b k,Executed c s t m b adjust (adjusted c epoch i d) k
      (c.space s.heap m + act.reserve c epoch i) (2*N+62+act.allowance c epoch i) 7 := by
  let a := prepared s
  obtain ⟨init,line_,dest,target,low,high,null⟩ := prep_runs s
  have sz : s.size ≤ c.space s.heap m := old.space
  cases d with
  | none =>
    have no : emptyPtr.target a=some true := by
      change s.reg (pin 1)=.nil at ok
      simp [emptyPtr,Comparison.target,a,dest,null,ok]
    have run := Routine.seq_runs (pin 46) init
      (Routine.branch_runs (P:=Routine.skip _ _) (Q:=assigned) no (Routine.skip_runs a))
    refine ⟨a,m,_,run.mono le_rfl ?_,BucketMemory.Native.Transition.id old.joint old.aligned,
      old,Nat.le_add_right ..,?_⟩
    · change max s.size (max s.size s.size) ≤ c.space s.heap m+0
      omega
    · dsimp only [effect,Change.allowance]
      omega
  | some z =>
    obtain ⟨handle,active,valid⟩ := ok
    have yes : emptyPtr.target a=some false := by
      simp [emptyPtr,Comparison.target,a,dest,null,handle]
    have enabled : Enabled c epoch i z a.heap (a.reg (pin 42)) (a.reg (pin 43))
        (epoch.db.links.actual.owner i) := by
      dsimp only [a];rw [low,high];exact valid
    obtain ⟨t,b,k,go⟩ := ready_runs bound a old line (line_.trans ptr) z active (target.trans handle) enabled null
    have run := Routine.seq_runs (pin 46) init
      (Routine.branch_runs (P:=Routine.skip _ _) (Q:=assigned) yes go.run)
    rw [←effect_output]
    refine ⟨t,b,_,run.mono le_rfl ?_,go.transition,go.ready,go.space,?_⟩
    · exact max_le (sz.trans (Nat.le_add_right _ _)) (max_le (sz.trans (Nat.le_add_right _ _)) le_rfl)
    · dsimp only [effect]
      have := go.paid;omega

/-- Direct comparison with the symbolic operation used by a tagged epoch. -/
theorem symbolic_adjust_runs (s : Full) (old : At c s.heap m epoch) (line : c.line i)
    (ptr : s.reg (pin 0)=.ptr (c.registry.nodes.address (.line i)))
    (d : Option IntervalTree.Sentinels.Symbolic.Placement)
    (ok : Inputs c epoch i s (d.map (Placement.named c.tag))) :
    let act := effect c epoch i (d.map (Placement.named c.tag))
    let out := IntervalTree.Sentinels.Symbolic.adjust baseHeap.toVerticalHeap c.point
      (IntervalTree.Sentinels.Symbolic.powers c.tag) epoch.tree epoch.db i d
    ∃ t b k,Executed c s t m b adjust {epoch with db:=out.ret.data} k
      (c.space s.heap m + act.reserve c epoch i) (2*NavigationCompare.clock+62+act.allowance c epoch i) 7 := by
  have run := adjust_runs le_rfl s old line ptr _ ok
  unfold adjusted at run
  rw [adjust_named] at run
  exact run

end DCH.Primal.Physical.ChartIndex.Buckets
