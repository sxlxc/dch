module

public import DCH.Parametric.RecordStore
import Mathlib.Tactic

/-! Execute the whole mutable secondary receipt stream from original line handles and bounded record-local exponent reads. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys
open Parametric Cslib.Algorithms.Lean BTree
open scoped Classical

variable {H : Type} {D : ℕ→ℕ}
abbrev Edit := ℕ × Option Target

def writeAll (hp : VerticalHeap H D) (point : ℕ→Point) :=
  walk (fun s (e : Edit) => write hp point s e.1 e.2)

def editNamed (tag : Point→ℕ) (e : Symbolic.Edit) : Edit := (e.1,e.2.map (Target.named tag))
theorem writes_named (tag : Point→ℕ) (hp : VerticalHeap H D) (point : ℕ→Point) (s : Symbolic.Mutable H) (xs : List Symbolic.Edit) :
    writeAll hp point (Mutable.named tag s) (xs.map (editNamed tag))=liftRun (Mutable.named tag) (Symbolic.writeAll hp point (powers tag) s xs) :=
  walk_named _ _ _ _ (fun a b => write_named tag hp point a b.1 b.2) _ _

def edits (r : Report) (u : ℕ) : List Edit :=
  r.arcs.map (fun a => (a.line.ticket,some ⟨(r.lo,r.hi),⟨u,a.lo,a.hi⟩⟩))
theorem edits_named (tag : Point→ℕ) (r : Symbolic.Report) (u : ℕ) :
    edits (Report.named tag r) u=(Symbolic.blockEdits tag r u).map (editNamed tag) := by
  simp [edits,Report.named,Symbolic.blockEdits,Function.comp_def,Arc.named,editNamed,Target.named,Placement.named,Row.ofPoint]
def writeChunk (hp : VerticalHeap H D) (point : ℕ→Point)
    (s : Mutable H) (r : Report) : Run (Mutable H) :=
  let home := location s r.lo r.hi
  match home.ret.data with
  | none => ⟨⟨s,home.ret.clock+1⟩,home.time+1⟩
  | some u =>
    let edits := writeAll hp point s (edits r u)
    ⟨⟨edits.ret.data,home.ret.clock+3*r.arcs.length+edits.ret.clock+1⟩,home.time+3*r.arcs.length+edits.time+1⟩

theorem writeChunk_named (tag : Point→ℕ) (hp : VerticalHeap H D) (point : ℕ→Point) (s : Symbolic.Mutable H) (r : Symbolic.Report) :
    writeChunk hp point (Mutable.named tag s) (Report.named tag r)=liftRun (Mutable.named tag) (Symbolic.writeChunk hp point (powers tag) tag s r) := by
  have home := location_named tag s r.lo r.hi
  simp only [writeChunk,Symbolic.writeChunk,show (Report.named tag r).lo=Key.named tag r.lo from rfl,
    show (Report.named tag r).hi=Key.named tag r.hi from rfl,home]
  cases (Symbolic.location (powers tag) s r.lo r.hi).ret.data with
  | none => rfl
  | some u => simp only [edits_named,writes_named,liftRun,show (Report.named tag r).arcs.length=r.arcs.length from List.length_map ..]
def endpoints (rs : List Report) := rs.flatMap (fun r => [r.lo,r.hi])
def retired (xs : List ℕ) : List Edit := xs.map (fun i => (i,none))
theorem retired_named (tag : Point→ℕ) (xs : List ℕ) : retired xs=(Symbolic.retired xs).map (editNamed tag) := by
  simp [retired,Symbolic.retired,editNamed,Function.comp_def]
theorem endpoints_named (tag : Point→ℕ) (rs : List Symbolic.Report) :
    endpoints (rs.map (Report.named tag))=(Symbolic.endpoints rs).map (Key.named tag) := by
  induction rs with
  | nil => rfl
  | cons r rs ih => exact congrArg (Key.named tag r.lo :: Key.named tag r.hi :: ·) ih

def transact (hp : VerticalHeap H D) (point : ℕ→Point) (g : ℕ) (s : Mutable H)
    (gone : List ℕ) (rs : List Report) : Run (Mutable H) :=
  let first := keys hp point g s (endpoints rs)
  let removed := writeAll hp point first.ret.data (retired gone)
  let last := walk (writeChunk hp point) removed.ret.data rs
  let overhead := 4*rs.length+gone.length+3
  ⟨⟨last.ret.data,first.ret.clock+removed.ret.clock+last.ret.clock+overhead⟩,first.time+removed.time+last.time+overhead⟩

theorem transact_named (tag : Point→ℕ) (hp : VerticalHeap H D) (point : ℕ→Point) (g : ℕ) (s : Symbolic.Mutable H) (gone : List ℕ) (rs : List Symbolic.Report) :
    transact hp point g (Mutable.named tag s) gone (rs.map (Report.named tag))=
      liftRun (Mutable.named tag) (Symbolic.transact hp point (powers tag) tag g s gone rs) := by
  have wc := walk_named (Mutable.named tag) (Report.named tag) _ _ (writeChunk_named tag hp point)
  simp only [transact,Symbolic.transact,endpoints_named,keys_named,liftRun,retired_named tag,writes_named,wc,List.length_map]

inductive Call
  | publish (gone : List ℕ) (reports : List Report)
  | erase (i : ℕ)

def Call.named (tag : Point→ℕ) : Symbolic.Call→Call
  | .erase i => .erase i | .publish old rs => .publish old (rs.map (Report.named tag))

def Call.exec (hp : VerticalHeap H D) (point : ℕ→Point) (j : ℕ) (s : Mutable H) :
    Call → Run (Mutable H)
  | .publish old rs => RecordKeys.transact hp point (Kinetic.degree j) s old rs
  | .erase i =>
    let next := BucketMemory.erase hp point s.db i
    ⟨⟨{s with db := next.ret},next.time+1⟩,next.time+1⟩

theorem Call.exec_named (tag : Point→ℕ) (hp : VerticalHeap H D) (point : ℕ→Point) (j : ℕ) (s : Symbolic.Mutable H) (c : Symbolic.Call) :
    (Call.named tag c).exec hp point j (Mutable.named tag s)=liftRun (Mutable.named tag) (c.exec hp point (powers tag) tag j s) := by
  cases c with
  | erase => rfl
  | publish old rs => exact transact_named ..
def run (hp : VerticalHeap H D) (point : ℕ→Point) (j : ℕ) (s : Mutable H) :
    List Call → Run (Mutable H)
  | [] => ⟨⟨s,0⟩,0⟩
  | c::cs =>
    let a := c.exec hp point j s
    let b := run hp point j a.ret.data cs
    ⟨⟨b.ret.data,a.ret.clock+b.ret.clock⟩,a.time+b.time⟩

theorem run_named (tag : Point→ℕ) (hp : VerticalHeap H D) (point : ℕ→Point) (j : ℕ) (s : Symbolic.Mutable H) (cs : List Symbolic.Call) :
    run hp point j (Mutable.named tag s) (cs.map (Call.named tag))=liftRun (Mutable.named tag) (Symbolic.run hp point (powers tag) tag j s cs) := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons,run,Symbolic.run,Call.exec_named,liftRun,ih]

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys
