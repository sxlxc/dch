module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.Machine.LostEqualityFeedFrame
public import DCH.Merger.Machine.LostEqualityBoundPorts

/-! Sweep the addressed phase output to recover both directory
positions and run the guard writer on the actual decoded jobs. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open Overlay
open scoped Classical

variable {S V T : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "Bnd" => SiteBand S T G
local notation "EdgeEq" => EdgeEquality S T G
local notation "End" => SiteEnd S T G

/-- Three register moves and a dispatch. Temporary list cells and
fold frames are charged to decode and dead on return. The caller
may count the whole cost as an upper bound on temporary records. -/
def prime (s : Mem) (l r : ℕ) := ((s.put 60 (.ptr l)).put 61 (.ptr r)).put 80 .nil

def PortStream.Runs (input : PortStream) (s t : Mem) (work : ℕ) :=
  ∃batch ticks,input.decode.ret=some batch ∧
    Feed batch.jobs (prime s batch.low batch.high) t ticks ∧
    work=input.decode.time+4+ticks

def targets (owner : SiteKey→ℕ) (ds : List Draft) := ds.map (fun d => owner d.key)

theorem target_names {a b : End} (ss : Sites table a b) (owner : SiteKey→ℕ) (faces : Point→EndRow) :
    targets owner (drafts faces ss)=ss.records.map (fun d => owner (ownerKey d)) := by
  simpa only [targets,List.map_map,Function.comp_def] using congrArg (List.map owner) (draft_keys faces ss)

variable (owner : SiteKey→ℕ) (pub faces : Point→EndRow)

variable {a b c e : SiteEnd S V G} {whole : Sites table a b} {part : whole.Local c e}
  {first last : SiteEnd S T G} {after_ : Sites table first last} {n : ℕ} {patch : ArchivePatch part after_ n}
  {arr : ColumnArray (UpperChain (discretize T G))} {work : ℕ}

local notation "jobs" => drafts faces patch.window.live
local notation "primed" s => prime s (owner (ownerKey (ArchivePatch.low patch))) (owner (ownerKey (ArchivePatch.high patch)))

theorem run_stream (stream : PhaseStream patch arr work) (s : Mem)
    (nd : (targets owner jobs).Nodup) (idle : Idle s.heap (targets owner jobs)) :
    let input := portStream owner pub faces stream.margins stream.raw
    ∃t time,input.Runs s t time ∧ time≤12*n+32*patch.window.live.records.length+52 ∧
      Pending t.heap owner pub (List.reverse jobs) ∧ t.reg 80=guardHead owner (List.reverse jobs) ∧
      t.reg 60=.ptr (owner (ownerKey patch.low)) ∧ t.reg 61=.ptr (owner (ownerKey patch.high)) ∧
      FeedFrame (primed s) t (targets owner jobs) := by
  have decoded := decode_ports owner pub faces stream
  let batch : Batch := ⟨owner (ownerKey patch.low),owner (ownerKey patch.high),
    List.map (Draft.args owner pub) jobs⟩
  have live (d) (m : d∈jobs) : owner d.key∈s.heap.keys :=
    Retained.read_live (idle _ (List.mem_map.mpr ⟨d,m,rfl⟩))
  obtain ⟨t,run,queued,cur,frame⟩ := feed (pub:=pub) (owner:=owner) (primed s) jobs [] trivial rfl
    (by rw [List.append_nil];exact nd) live
  rw [List.append_nil] at queued cur
  refine ⟨t,_,⟨batch,_,decoded.1,run,rfl⟩,?_,queued,cur,frame.2.2 60 (by unfold safePort;decide),frame.2.2 61 (by unfold safePort;decide),frame⟩
  have size := draft_count faces patch.window.live
  have bound := decoded.2
  omega

theorem FeedFrame.prime_ports {low high}
    (f : FeedFrame (prime s low high) t ids) (j : Reg)
    (m : j∈[0,1,2,3,5,16,17,19,24,25,26,27,49]) : t.reg j=s.reg j := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    exact f.2.2 _ (by unfold safePort;decide)

end DCH.Merger.Physical.PaperReplace.EqualityIndex
