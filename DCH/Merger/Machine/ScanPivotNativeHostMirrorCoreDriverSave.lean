module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverParked
import Mathlib.Tactic

/-! Park both root and finger after the recorded pause, retaining the exact search token and updated credit. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

namespace Driver
open Shadow Direct.Junction

open OracleArray OracleArray.ProbeTree.Junction
variable {X : Finset Point} {sl : Slice (SiteInput X)} {loc : Point → ℕ}
variable {xs : List ℕ} {h : Storage} {a : Ptr}

open OracleArray.ProbeTree
variable {red blue : Option Point}

open Dynamic

variable {k j u : Storage} {b : FBody} {w : Word} {n m : ℕ}

open Historical Ordinary
variable {T : Finset Point} {G : Finset Shortcut} {p q : SiteEnd X T G}
  {ps : PayloadState X} {call : PayloadQuery ps p q} {ix : Ordinary.Index}
  {spent : ℕ} {old : Ptr → Bool × Bool} {s t : Mem}

variable {root cursor : Word} {base : Finset ℕ} {fee : ℕ}

theorem Parked.reopen (park : Parked h base xs ix root cursor)
    (loaded : Loaded xs ix spent (numericToken ps))
    (frame : Frame base h s.heap) (win : Segment s.heap xs)
    (low : s.reg 139=encode ix.finger.base) (body : s.reg 140=cursor) :
    At s xs ix.finger ∧ Stored s.heap xs (.rise ix.tree) root := by
  have values_ : Dynamic.values false ix.tree=xs.map Ptr.cell := (values_zero _ _).trans loaded.1
  have full : Covers xs (Body.rise ix.tree).rows := by
    rw [Body.rows,values_]
    intro p hit
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp hit
    exact m
  refine ⟨⟨low,park.lower,?_⟩,park.full.transport frame park.segment win park.tree full⟩
  rw [body]
  exact park.body.transport frame park.segment win park.branch (source_rows loaded)

theorem Install.rooted (i : Install h xs k ix root fee) (win : Segment h xs) :
    Parked k h.keys xs ix root root := by
  have keep := i.nodes.run.owned
  have ready := i.nodes.ready
  have seen := more win i.nodes.run.keeps
  rw [i.closed]
  exact ⟨seen,ready,keep,ready,keep,trivial⟩

theorem Install.saved (i : Install h xs k ix root fee) (win : Direct.Junction.Window h loc sl xs)
    (ex : Physical.Extends k s.heap) (port : s.reg 140=root)
    (args : InputsAt s xs p.redExit q.blueExit) {f : PayloadQuery (.fresh sl) p q}
    (v : PayloadPause f) :
    ∃t out n u,beginQuery.Runs s t (1000*n+6) s.size ∧ Same s t ∧
      Parked t.heap h.keys xs out root (t.reg 140) ∧ t.reg 139=encode out.finger.base ∧
      Pause s.heap xs Ordinary.all ix v out n ∧ Loaded xs out u (numericToken v.saved) ∧
      1000*n+6+1000*credit out u (numericToken v.saved)≤
        1000*Dynamic.bank ix.tree+20000000*f.answer.2+6 := by
  obtain ⟨t,out,n,u,run,same,walk,ready,exec,loaded,bill⟩ := i.pause win ex port args v
  have keep : Physical.Extends k t.heap := same.heap.symm ▸ ex
  refine ⟨t,out,n,u,run,same,⟨more win.segment (i.nodes.run.keeps.trans keep),?_,
    i.nodes.run.owned.extend keep,ready.root,i.parked ex port walk,ready.mem⟩,
    ready.base,exec,loaded,bill⟩
  rw [exec.1]
  exact i.nodes.stored t.heap keep

end Driver

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
