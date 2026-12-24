module
public import DCH.Unified.Merger.PhysMergerFinal.Provenance.Work
public import DCH.Unified.Merger.PhysMergerFinal.Classified
import all DCH.Unified.Merger.PhysMergerFinal.Classified
import all DCH.Unified.Merger.PhysMergerFinal.Prepare
import all DCH.Unified.Merger.PhysMergerFinal.Recall
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f s out}

open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (volume)
open Probe (TableMem TableWidth Count)

open Finish.Checkpoint

def beforeCursors (flip b : Bool) : Halves CursorWidth :=
  ((checkpoint flip b).bank 6).after (cursorArg 19) setCursors

def beforeInspect (flip b : Bool) : Halves RecallWidth :=
  (((beforeCursors flip b).bank 1).bank 3).before (recallArg 19) savePivot

def beforeRelease (flip b : Bool) : Halves TableWidth :=
  ((((beforeInspect flip b).bank 1).bank R_tp).bank Count).after (editArg 19) (Probe.inspect b)

def frontSnapshot (u : TableMem) : SpineFront.FrontMem := (initialState u).base.base

private theorem atOpen {s : CursorMem} {q : SpineFront.FrontMem} {a k : ℕ}
    (log : Trace (checkpoint flip b) s.base (q.extend s.base.extra) out (rate*(1+k)) a)
    (fill : setCursors.Runs (out.extend s.extra) t 764 out.size)
    (size : out.size ≤ a) :
    Trace (beforeCursors flip b) s ((q.extend s.base.extra).extend s.extra) t
      (fullRate*(1+k)) a := by
  have rr := (log.bank s.extra).after (cursorArg 19) fill
  rw [Store.extend_base] at rr
  exact rr.mono (total rate k) (max_le le_rfl size)

private theorem atRecall {s : RecallMem} {q : CursorMem} {a k price : ℕ} {v : Loc}
    (tr : Trace (beforeCursors flip b) s.base.base q t (price*(1+k)) a)
    (save : savePivot.Runs ((s.base.base.extend s.base.extra).extend s.extra)
      (record s.base.base v) 9 s.size)
    (size : s.size ≤ a) :
    Trace (beforeInspect flip b) s (record q v) (record t v) (overhead price*(1+k)) a := by
  have prior := ((tr.bank (oldKey v)).bank (oldFields v)).before (recallArg 19) save
  rw [Store.extend_base,Store.extend_base] at prior
  exact prior.mono (withSnapshot price k) (max_le size le_rfl)

private theorem snapshot {q : SpineFront.FrontMem}
    {v : Loc} {s : TableMem} :
    frontSnapshot ((((record ((q.extend (initialState s).base.extra).extend
      (initialState s).extra) v).extend s.base.base.extra).extend s.base.extra).extend s.extra) = q := by
  simp only [frontSnapshot,initialState,record,Store.base_extend]

set_option maxRecDepth 5796 in
theorem beginView_runs_at {D : Directory} {s : TableMem} {k : ℕ}
    {x : Data} (at_ : SpineCore.AtView D root I K u k h x p)
    (guards : SpineFront.EditGuardsAt x root u h I J K G b flip p xs)
    (edit : PerturbedEdit I K b p xs J G flip)
    (sp : Split s.heap h f) (ptr : s.reg (editArg 0) = .ptr (u p))
    (top : s.reg (editArg 9) = .ptr root)
    (dir : DirStored10 D f (I.points ∪ xs.toFinset))
    (pkt : Supplied D f (s.reg (editArg 1)) flip xs) :
    let work := editRate*(1+xs.length)
    let peak := editSpace*(volume I + xs.length) + f.keys.card
    ∃ (y : TableMem) (mid : CursorMem) (out : Memory)
      (job : Work root I J K G u b flip p xs h f (initialState s).base out),
      (beginEdit flip b).Runs s y work peak ∧ SweepAudit (beginEdit flip b) s y work peak ∧
      (prepare flip b).Runs (initialState s) mid (fullRate*(1+xs.length))
        (space*(volume I + xs.length) + f.keys.card) ∧
      Nonempty (Enclosed job mid) ∧ y.base.base.base = record mid job.a.pivot ∧
      Probe.Reading job y ∧ Built job ∧ job.x = x ∧
        ∃ u, Trace (beforeRelease flip b) s u y work peak ∧ frontSnapshot u = job.t := by
  intro work peak
  let start : RecallMem := s.base.base.base
  let src := start.base.base
  obtain ⟨out,run,_,job,same,built,log⟩ := audited_runs_at (s:=src.base) at_ edit guards
    sp ptr top dir pkt
  obtain ⟨mid,fill,⟨enc⟩⟩ := job.enclose src.extra
  have first := (program flip b).bank_runs src.extra run
  rw [Store.extend_base] at first
  have go : (prepare flip b).Runs src mid (fullRate*(1+xs.length))
      (space*(volume I + xs.length) + f.keys.card) :=
    (Routine.seq_runs (cursorArg 19) first fill).mono (total rate xs.length)
      (max_le le_rfl run.output_size)
  have pre := compose (job.recall_runs (s₀:=src) ptr start.base.extra start.extra) go
  change (capture flip b).Runs ((start.base.base.extend start.base.extra).extend start.extra)
    (record mid job.a.pivot) _ _ at pre
  rw [Store.extend_base,Store.extend_base] at pre
  obtain ⟨y,check,_,kept,read⟩ := Probe.inspect_runs enc s.base.base.extra s.base.extra s.extra
  have lifted := (((capture flip b).bank 1).bank R_tp).bank_runs s.extra
    (((capture flip b).bank 1).bank_runs s.base.extra ((capture flip b).bank_runs s.base.base.extra pre))
  unfold start at lifted
  rw [Store.extend_base,Store.extend_base,Store.extend_base] at lifted
  have whole : (beginEdit flip b).Runs s y work peak :=
    (Routine.seq_runs (editArg 19) lifted check).mono (bill ..)
      (cap (by unfold volume;omega) go.output_size)
  have tr := atOpen (s:=src) log fill run.output_size
  have prep := atRecall (s:=start) tr (job.recall_runs (s₀:=src) ptr start.base.extra start.extra)
    go.input_size
  have rest := ((prep.bank s.base.base.extra).bank s.base.extra).bank s.extra
  unfold start at rest
  rw [Store.extend_base,Store.extend_base,Store.extend_base] at rest
  have recorded := (rest.after (editArg 19) check).mono (bill ..)
    (cap (by unfold volume;omega) go.output_size)
  exact ⟨_,_,_,job,whole,sweep_audit whole,go,⟨enc⟩,kept,read,built,same,_,recorded,snapshot (s:=s) (v:=job.a.pivot)⟩

theorem beginAudited_runs_at {D : Directory} {s : TableMem} {k : ℕ}
    {x : Data} (rep : Ready D root I K u k h) (at_ : SpineCore.AtGraph D root I K u k h x)
    (edit : PerturbedEdit I K b p xs J G flip)
    (sp : Split s.heap h f) (ptr : s.reg (editArg 0) = .ptr (u p))
    (top : s.reg (editArg 9) = .ptr root)
    (dir : DirStored10 D f (I.points ∪ xs.toFinset))
    (pkt : Supplied D f (s.reg (editArg 1)) flip xs) :
    let work := editRate*(1+xs.length)
    let peak := editSpace*(volume I + xs.length) + f.keys.card
    ∃ (y : TableMem) (mid : CursorMem) (out : Memory)
      (job : Work root I J K G u b flip p xs h f (initialState s).base out),
      (beginEdit flip b).Runs s y work peak ∧ SweepAudit (beginEdit flip b) s y work peak ∧
      (prepare flip b).Runs (initialState s) mid (fullRate*(1+xs.length))
        (space*(volume I + xs.length) + f.keys.card) ∧
      Nonempty (Enclosed job mid) ∧ y.base.base.base = record mid job.a.pivot ∧
      Probe.Reading job y ∧ Built job ∧ job.x = x ∧
        ∃ u, Trace (beforeRelease flip b) s u y work peak ∧ frontSnapshot u = job.t :=
  beginView_runs_at (s:=s) (at_.view p) (SpineFront.EditGuards.on (rep.edit edit) x) edit sp ptr top dir pkt

theorem beginAudited_runs {D : Directory} {s : TableMem} {k : ℕ}
    (rep : Ready D root I K u k h) (edit : PerturbedEdit I K b p xs J G flip)
    (sp : Split s.heap h f) (ptr : s.reg (editArg 0) = .ptr (u p))
    (top : s.reg (editArg 9) = .ptr root)
    (dir : DirStored10 D f (I.points ∪ xs.toFinset))
    (pkt : Supplied D f (s.reg (editArg 1)) flip xs) :
    let work := editRate*(1+xs.length)
    let peak := editSpace*(volume I + xs.length) + f.keys.card
    ∃ (y : TableMem) (mid : CursorMem) (out : Memory)
      (job : Work root I J K G u b flip p xs h f (initialState s).base out),
      (beginEdit flip b).Runs s y work peak ∧ SweepAudit (beginEdit flip b) s y work peak ∧
      (prepare flip b).Runs (initialState s) mid (fullRate*(1+xs.length))
        (space*(volume I + xs.length) + f.keys.card) ∧
      Nonempty (Enclosed job mid) ∧ y.base.base.base = record mid job.a.pivot ∧
      Probe.Reading job y ∧ Built job ∧
        ∃ u, Trace (beforeRelease flip b) s u y work peak ∧ frontSnapshot u = job.t := by
  obtain ⟨x,at_⟩ := rep.rep.layout
  obtain ⟨y,mid,out,job,go,audit,run,enc,eq,bits,built,_,log⟩ :=
    beginAudited_runs_at (s:=s) (x:=x) rep at_ edit sp ptr top dir pkt
  exact ⟨y,mid,out,job,go,audit,run,enc,eq,bits,built,log⟩

end DCH.Unified.Merger.PhysMergerFinal.Start
