module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.Machine.LostEqualityClosePorts

/-! Get the extreme guard references of a nonempty closed phase
stream. A tail-recursive walk reads the high guard of each band.
It includes a terminal test and does not allocate any site rows. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open Cslib.Algorithms.Lean Overlay
open scoped Classical

variable {S V T : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "Bnd" => SiteBand S T G
local notation "EdgeEq" => EdgeEquality S T G
local notation "End" => SiteEnd S T G

def PortBand.low : PortBand → Option ℕ
  | .forward l _ => some l.guard
  | .reverse l _ => l.map EndPort.guard

def PortBand.high : PortBand → Option ℕ
  | .forward _ r => some r.guard
  | .reverse _ r => r.map EndPort.guard

def lastGuard (high : Option ℕ) : List PortBand → TimeM ℕ (Option ℕ)
  | [] => do
    TimeM.tick 1
    pure high
  | b::bs => do
    TimeM.tick 4
    lastGuard b.high bs

def guardRange (bands : List PortBand) : TimeM ℕ (Option (ℕ × ℕ)) := do
  TimeM.tick 4
  let hi ← lastGuard none bands
  pure (do
    let b ← bands.head?
    let x ← b.low
    let y ← hi
    pure (x,y))
variable (owner : SiteKey→ℕ) (pub faces : Point→EndRow)
local notation "enc" => portBand owner pub faces

theorem last_guard {a b : End} (ss : Sites table a b) (init : Option ℕ)
    (valid : ss.records=[] → init=some (owner (ownerKey a))) :
    let xs := ss.bands.map enc
    (lastGuard init xs).ret=some (owner (ownerKey b)) ∧
    (lastGuard init xs).time=4*ss.records.length+1 := by
  induction ss generalizing init with
  | done => exact ⟨valid rfl,rfl⟩
  | @step x y z c s ih =>
    have next : (enc c.band).high=some (owner (ownerKey y)) := by cases c <;> rfl
    have answer := ih _ (fun _ => next)
    simp only [Sites.bands,List.map_cons,lastGuard,TimeM.ret_bind,TimeM.time_bind,TimeM.time_tick,
      Sites.records,List.length_cons]
    exact ⟨answer.1,by rw [answer.2];omega⟩

theorem extreme_guards {a b : End} (ss : Sites table a b) (span : a.point.1<b.point.1) :
    let xs := ss.bands.map enc
    (guardRange xs).ret=some (owner (ownerKey a),owner (ownerKey b)) ∧
    (guardRange xs).time=4*ss.records.length+5 := by
  have ne : ss.records≠[] := by
    cases ss with
    | done => exact (lt_irrefl _ span).elim
    | step => exact List.cons_ne_nil _ _
  have hi := last_guard owner pub faces ss none (fun m => (ne m).elim)
  simp only [guardRange,TimeM.ret_bind,TimeM.time_bind,TimeM.time_tick,TimeM.time_pure,hi.1,hi.2]
  refine ⟨?_,by omega⟩
  cases ss with
  | done => exact (lt_irrefl _ span).elim
  | step c => cases c <;> rfl

/-- The interval and requests come from one fusion pass. -/
structure Batch where
  low : ℕ
  high : ℕ
  jobs : List GuardArgs

def PortStream.decode (input : PortStream) : TimeM ℕ (Option Batch) := do
  let fused ← input.fuse
  let ends ← guardRange fused
  let jobs ← readAll PortBand.args fused
  TimeM.tick 4
  pure (do
    let e ← ends
    let ds ← jobs
    pure ⟨e.1,e.2,ds⟩)

variable {a b c e : SiteEnd S V G} {whole : Sites table a b} {part : whole.Local c e}
  {first last : SiteEnd S T G} {after_ : Sites table first last} {n : ℕ} {patch : ArchivePatch part after_ n}
  {arr : ColumnArray (UpperChain (discretize T G))} {work : ℕ}

theorem decode_ports (stream : PhaseStream patch arr work) :
    let input := portStream owner pub faces stream.margins stream.raw
    let rows := patch.window.live
    input.decode.ret=some ⟨owner (ownerKey patch.low),owner (ownerKey patch.high),
      (drafts faces rows).map (Draft.args owner pub)⟩ ∧
    input.decode.time≤12*n+16*rows.records.length+47 := by
  obtain ⟨eq,bill⟩ := fuse_ports owner pub faces stream.margins stream.raw
  rw [←stream.closed] at eq
  have ends := extreme_guards owner pub faces patch.window.live stream.span
  have jobs := request_ports owner pub faces patch.window.live
  have size := stream.length
  simp only [PortStream.decode,TimeM.time_bind,TimeM.ret_bind,TimeM.ret_pure,TimeM.time_tick,TimeM.time_pure,
    eq,ends.1,ends.2,jobs.1,jobs.2]
  exact ⟨rfl,by omega⟩

end DCH.Merger.Physical.PaperReplace.EqualityIndex
