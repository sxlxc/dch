module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenRows
import Mathlib.Tactic

/-! Read the adjacent old site pair and the two stationary references flanking its old crossing. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

variable {first : First a target elapsed τ}


open PhysMergerStep Overlay Border Border.Sequence
open Historical Exchange ArchiveWindow
open Launch (edited oldInner)
open DisjointCoreCreate Relabel
open SpineCore.Init SpineCore.Init.Cross
set_option maxRecDepth 16384
namespace EnclosedSpan
variable {S T V : Finset Point} {H R : Finset Shortcut} {tab : CandidateTable S}
  {l r : SiteEnd S V H} {i j : SiteEnd S T H}
  {d : Passage first s y events div initial final work}
  {us vs : List SiteData}

open FingerTree24Mut (Step)
namespace Pull
abbrev Mem := Store 24 10
abbrev Code := Step 24 10
variable {st : Mem} {east : Bool} {arc guard : SiteData} {x : Data} {line : Line}

def headers (east : Bool) : Code := .seqList [
  .read 0 (if east then 8 else 7) 1,
  .read 0 2 2,.read 0 3 3,.read 0 4 4,.read 0 6 5,
  .read 1 2 6,.read 1 3 7,.read 1 4 8,.read 1 6 9]

def withHeads (s : Mem) (a z : SiteData) : Mem :=
  ((((((((s.put 1 (.ptr z.addr)).put 2 (.ptr a.lo.addr)).put 3 (.ptr a.hi.addr)).put 4
    a.handle).put 5 a.flags).put 6 (.ptr z.lo.addr)).put 7 (.ptr z.hi.addr)).put 8
    z.handle).put 9 z.flags

theorem headers_run (stock : Stock x st.heap east arc guard)
    (pos : st.reg 0 = .ptr arc.addr) :
    (headers east).exec st = some (withHeads st arc guard) := by
  obtain ⟨_,_,_,_,one⟩ := stock.header
  obtain ⟨_,_,_,_,two⟩ := stock.neighbor
  obtain ⟨_,lk,step⟩ := stock.step
  obtain rfl := Option.some.inj (lk.symm.trans one)
  cases east <;> simp [siteRow] at step <;>
    simp [headers,Step.seqList,Step.exec,Store.put,withHeads,siteRow,pos,one,two,step]

def descriptor (east : Bool) : Code := .seqList [
  .read (if east then 2 else 3) 2 10,
  .read 10 0 11,.read 10 1 12,
  .read 11 6 13,.read 12 6 14,
  .read (if east then 3 else 2) 4 15,
  .read (if east then 6 else 7) 4 16,
  .read (if east then 7 else 6) 4 17]

def withLine (s : Mem) (east : Bool) (a z : SiteData) (l : Line) : Mem :=
  (((((((s.put 10 (.ptr l.addr)).put 11 (.ptr l.a.cache)).put 12 (.ptr l.b.cache)).put
    13 (.ptr l.a.addr)).put 14 (.ptr l.b.addr)).put
    15 (.ptr (Boundary.face (!east) a).vertex.addr)).put
    16 (.ptr (Boundary.face east z).vertex.addr)).put
    17 (.ptr (Boundary.face (!east) z).vertex.addr)

def backlink (h : Heap) (v : Loc) := ∃ r, h.lookup v.cache = some r ∧ r 6 = .ptr v.addr

theorem descriptor_run (stock : Stock x st.heap east arc guard)
    (atFace : line ∈ (Boundary.face east arc).line)
    (l : backlink st.heap line.a) (r : backlink st.heap line.b) :
    (descriptor east).exec (withHeads st arc guard) =
      some (withLine (withHeads st arc guard) east arc guard line) := by
  obtain ⟨_,lk,el⟩ := l
  obtain ⟨_,rk,er⟩ := r
  have a := stock.edge.lo
  have b := stock.edge.hi
  have c := stock.wing.lo.2.1
  have d := stock.wing.hi.2.1
  cases east
  · change arc.hi.line = some line at atFace
    have read := (b.2.2 _ atFace).2.2.1
    simp [descriptor,Step.seqList,Step.exec,Store.put,withLine,withHeads,
      a.2.1,b.2.1,c,d,boundRow,Boundary.face,atFace,read,lineRow,lk,rk,el,er]
  change arc.lo.line = some line at atFace
  have read := (a.2.2 _ atFace).2.2.1
  simp [descriptor,Step.seqList,Step.exec,Store.put,withLine,withHeads,
    a.2.1,b.2.1,c,d,boundRow,Boundary.face,atFace,read,lineRow,lk,rk,el,er]

def load (east : Bool) : Routine 24 10 :=
  .seq 23 ((headers east).toRoutine 23) ((descriptor east).toRoutine 23)

def loaded (s : Mem) (east : Bool) (a z : SiteData) (l : Line) : Mem :=
  withLine (withHeads s a z) east a z l

theorem load_runs (stock : Stock x st.heap east arc guard)
    (pos : st.reg 0 = .ptr arc.addr) (atFace : line ∈ (Boundary.face east arc).line)
    (l : backlink st.heap line.a) (r : backlink st.heap line.b) :
    (load east).Runs st (loaded st east arc guard line) 33 st.size := by
  have one := (Step.sound _ 23 (headers_run stock pos)).1
  have two := (Step.sound _ 23 (descriptor_run stock atFace l r)).1
  exact (Routine.seq_runs 23 one two).mono le_rfl (max_le le_rfl le_rfl)

end Pull
end EnclosedSpan

end DCH.Unified.Merger.PhysMergerFinal.Finish
