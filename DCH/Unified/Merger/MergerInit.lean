module

public import DCH.Unified.Merger.MergerInit.Interface
import Mathlib.Tactic

/-! Physical initialization from the two public input packets.

The gate pass advances the two edge cursors by increasing right endpoint.
The selection pass follows three monotone cursors for the origins and two
ray exits. Each direction supplies its linked records to the family sweep.

The packed intermediate lists preserve all symbolic values while the native
writer gives the output graph its own tagged points and columns. The directory
uses fields 1 and 2 for padded sources, 3 through 8 for the two triples of
band, guard and shortcut heads, and 9 for the shared auxiliary list. The
eighteen temporary chains are released before the directory is updated.

`FullMergerState.linked` exposes the published lists on the owned heap.
`initFullState_reclaim_runs` keeps the caller's frame. The round trip also
releases the caller's output packet to recover the original input heap.
-/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

/-- Initialize both directional certificates on the raw packet interface.
The low bank retains the public report and directory pointers. -/
def initFullStateRoutine : Routine FullRegs 10 := Pipeline.program

theorem initFullStateRoutine_runs (d : Directory) (I : Inputs) (s : Store FullRegs 10)
    (frame : Rows 10) (aAddrs bAddrs : List ℕ) (legal : I.Legal)
    (heap : s.heap = frame) (dir : DirStored10 d frame I.points)
    (left : Packet10 d frame (s.reg ⟨0,by have := hregs;omega⟩) I.left aAddrs)
    (right : Packet10 d frame (s.reg ⟨1,by have := hregs;omega⟩) I.right bAddrs)
    (_na : aAddrs.Nodup) (_nb : bAddrs.Nodup) :
    ∃ t owned outRows root loc work outAddrs,
      initFullStateRoutine.Runs s t work (C_init*(1+I.left.length+I.right.length)+frame.keys.card) ∧
      t.heap = owned ∪ outRows ∪ frame ∧
      owned.Disjoint frame ∧ outRows.Disjoint frame ∧ owned.Disjoint outRows ∧
      outRows.keys = outAddrs.toFinset ∧ outAddrs.Nodup ∧
      t.reg ⟨9,by have := hregs;omega⟩ = .ptr root ∧
      FullMergerState d root I loc owned ∧
      ReportPacket10 d t.heap loc (t.reg ⟨0,by have := hregs;omega⟩) I.visible outAddrs ∧
      work + initPotential I ≤ C_init*(1+I.left.length+I.right.length) := by
  obtain ⟨t,k,run,res,le⟩ := Pipeline.program_runs d I s frame aAddrs bAddrs legal heap dir left right
  obtain ⟨o,out,root,loc,ads,h,df,ofr,dis,keys,nd,ptr,rep,pkt⟩ := res.rows
  exact ⟨t,o,out,root,loc,k,ads,run,h,df,ofr,dis,keys,nd,ptr,rep,pkt,le⟩

/-- Creation with the existential potential used by `PhysMerger.create_runs`. -/
theorem create_runs (d : Directory) (I : Inputs) (s : Store FullRegs 10)
    (frame : Rows 10) (aAddrs bAddrs : List ℕ) (legal : I.Legal)
    (heap : s.heap = frame) (dir : DirStored10 d frame I.points)
    (left : Packet10 d frame (s.reg ⟨0,by have := hregs;omega⟩) I.left aAddrs)
    (right : Packet10 d frame (s.reg ⟨1,by have := hregs;omega⟩) I.right bAddrs)
    (na : aAddrs.Nodup) (nb : bAddrs.Nodup) :
    ∃ t owned outRows root loc phi work outAddrs,
      initFullStateRoutine.Runs s t work (C_init*(1+I.left.length+I.right.length)+frame.keys.card) ∧
      t.heap = owned ∪ outRows ∪ frame ∧
      owned.Disjoint frame ∧ outRows.Disjoint frame ∧ owned.Disjoint outRows ∧
      outRows.keys = outAddrs.toFinset ∧ outAddrs.Nodup ∧
      t.reg ⟨9,by have := hregs;omega⟩ = .ptr root ∧
      InitRep d root I loc phi owned ∧
      ReportPacket10 d t.heap loc (t.reg ⟨0,by have := hregs;omega⟩) I.visible outAddrs ∧
      work + phi ≤ C_init*(1+I.left.length+I.right.length) := by
  obtain ⟨t,o,out,root,loc,k,ads,go,h,df,ofr,dis,keys,nd,ptr,rep,pkt,le⟩ :=
    initFullStateRoutine_runs d I s frame aAddrs bAddrs legal heap dir left right na nb
  exact ⟨t,o,out,root,loc,initPotential I,k,ads,go,h,df,ofr,dis,keys,nd,ptr,⟨rep,rfl⟩,pkt,le⟩

/-- Reclaiming the owned portion of the result leaves the returned report live. -/
theorem reclaim_report_frame {d : Directory} {I : Inputs} {root : ℕ} {loc : LocatorTable}
    {owned out frame : Rows 10} (s : Store FullRegs 10)
    (rep : FullMergerState d root I loc owned) (heap : s.heap = owned ∪ out ∪ frame)
    (df : owned.Disjoint frame) (dis : owned.Disjoint out)
    (ptr : s.reg ⟨9,by have := hregs;omega⟩ = .ptr root) :
    ∃ t work, reclaimBandsRoutine.Runs (front s) t work s.size ∧
      t.heap = out ∪ frame ∧ work ≤ 64*(1+owned.keys.card) :=
  reclaimBandsRoutine_runs (front s) rep.layout (heap.trans (rows_union_assoc ..))
    (rows_disjoint_union_right.mpr ⟨dis,df⟩) ptr

/-- A complete round trip, including the separately owned output packet. -/
theorem initFullState_roundtrip (d : Directory) (I : Inputs) (s : Store FullRegs 10)
    (frame : Rows 10) (aAddrs bAddrs : List ℕ) (legal : I.Legal)
    (heap : s.heap = frame) (dir : DirStored10 d frame I.points)
    (left : Packet10 d frame (s.reg ⟨0,by have := hregs;omega⟩) I.left aAddrs)
    (right : Packet10 d frame (s.reg ⟨1,by have := hregs;omega⟩) I.right bAddrs)
    (na : aAddrs.Nodup) (nb : bAddrs.Nodup) :
    let n := 1+I.left.length+I.right.length
    ∃ t u owned root loc work releaseWork,
      initFullStateRoutine.Runs s t work (C_init*n+frame.keys.card) ∧
      FullMergerState d root I loc owned ∧ work + initPotential I ≤ C_init*n ∧
      disposeFullStateRoutine.Runs t u releaseWork t.size ∧ u.heap = frame ∧
      releaseWork ≤ 72*(1+owned.keys.card) := by
  obtain ⟨t,o,out,root,loc,k,ads,go,h,df,ofr,dis,keys,nd,ptr,rep,pkt,le⟩ :=
    initFullStateRoutine_runs d I s frame aAddrs bAddrs legal heap dir left right na nb
  obtain ⟨u,l,run,e,cost⟩ := initFullState_dispose_runs t rep h df ofr dis keys nd ptr pkt
  exact ⟨t,u,o,root,loc,k,l,go,rep,le,run,e,cost⟩

end DCH.Unified.Merger.MergerInit
