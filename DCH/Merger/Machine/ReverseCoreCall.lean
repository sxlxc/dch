module

public import DCH.Merger.ReverseColumnBudget

public import DCH.Merger.Machine.ReverseBoundaryAction
public import DCH.Merger.Machine.ScanStreamCall

/-! Phase II from the actual raw stream. Charge all closed reverse
intervals, including the copy of the stationary clipped rows, against
the phase account and the symmetric point potential. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open Cslib.Algorithms.Lean Reestablish Overlay OracleArray TreeSplitter
open scoped Classical

variable {S T V : Finset Point} {G K : Finset Shortcut} {tab : CandidateTable T}
local notation "A" => ColumnArray (UpperChain T)
local notation "D" => UpperChain (discretize S K)
local notation "W" => sharpWindows T (discretize S K)
local notation "Bnd" => SiteBand S T G
local notation "X" => EdgeEquality S T G
local notation "Y" => EdgeEquality T S K
local notation "End" => SiteEnd S T G
local notation "Inv" => StoredBand T S K
local notation "Ev" => PhaseEvent T S K
local notation "rows_" => HeldSegment S K tab
variable {encode : SiteEnd S T G → PhaseRef} {raw bands : List (SiteBand S T G)}
local notation "enc" => packetBand encode

variable {table : CandidateTable S} {a b c e : SiteEnd S V G}
  {whole : Sites table a b} {part : whole.Local c e} {first last : SiteEnd S T G}
  {after_ : Sites table first last} {count : ℕ} {patch : ArchivePatch part after_ count}
  {arr : ColumnArray (UpperChain (discretize T G))} {phaseWork : ℕ}
  {back : ColumnArray (UpperChain T)} {oldTab : CandidateTable V}
  {rv : Opposite (K:=K) oldTab whole.bands} {rv' : Opposite (K:=K) tab after_.bands}
  {v : SpliceView} {l r : Point} {fetch : ReadCross}

def CoreCall (K : Finset Shortcut) (S : Finset Point) (tab : CandidateTable T) (fetch : ReadCross)
    (back : A) (src : PacketStream PhaseRef) (built : List (HeldSegment S K tab)) (time : ℕ) : Prop :=
  let readBack := corePackets src.bands
  ∃next ticks,ProcessCore K S tab fetch back readBack.ret next built ticks ∧ time=readBack.time+ticks

theorem core_call (stream : PhaseStream patch arr phaseWork)
    (second : stream.Second v rv back rv') (h : FringeInput part rv v l r T)
    (ok : ReadyPairs fetch D encode (closedBands stream.raw)) :
    ∃built time,CoreCall K S tab fetch back (packetStream encode stream.margins stream.raw) built time ∧
      built <:+: rv'.blocks ∧
      time+18*columnPotential S T≤438*phaseWork+18*columnPotential S V+54*v.fresh.length+71115 := by
  obtain ⟨core,last_,lookup,steps,log,within,_,_,spent⟩ := second
  obtain ⟨ticks,run,bill⟩ := process_core log ok
  have cut (k : Shortcut) (mk : k∈G) := (h.cuts k mk).shrink (Set.Subset.rfl : upperClosure S⊆_) h.shrink
  have model := RoofSite.on_domains h.gp h.dis cut h.domain
  have tile := (SiteBand.fuse_correct stream.tiling model).1
  have small : (closedBands stream.raw).Sublist (SiteBand.fuse stream.raw) := List.filter_sublist
  have charge := h.column_budget tile small (live_cuts stream)
  obtain ⟨exact_,cost,size⟩ := core_packets encode stream.raw
  refine ⟨core.blocks,(corePackets (stream.raw.map enc)).time+ticks,⟨last_,ticks,?_,rfl⟩,within,?_⟩
  · dsimp only [packetStream]
    rw [exact_]
    exact run
  have len := stream.paid
  unfold closedBands at charge size
  omega

/-- The result contains every new reverse segment including repaired
margins. Both traversals read the same Phase I packet buffer. -/
def SecondCall (v : SpliceView) (low high : Point)
    (before : List (HeldSegment S K oldTab)) (read : GuardAccess)
    (tab : CandidateTable T) (fetch : ReadCross) (back : A) (src : PacketStream PhaseRef)
    (built : List (HeldSegment S K tab)) (time : ℕ) : Prop :=
  ∃core work margin, CoreCall K S tab fetch back src core work ∧
    ReadBoundaries v read low high before fetch src.bands core built margin ∧ time=work+margin

/-- Keep the actual inner scans and the two open-end actions with the
same list of published blocks. Their split buffers supply Create Shortcuts. -/
def VisitedSecond (stream : PhaseStream patch arr phaseWork) (v : SpliceView)
    (rv : Opposite (K:=K) oldTab whole.bands) (back : A) (tab : CandidateTable T)
    (read : GuardAccess) (fetch : ReadCross) (built result : List (HeldSegment S K tab)) :=
  ∃(encode : SiteEnd S T G → PhaseRef)
    (core : Opposite (K:=K) tab (closedBands stream.raw)) (last_ : A)
    (lookup steps ticks estimate : ℕ),
    SecondTrace W tab back core last_ lookup steps ∧
    ProcessCore K S tab fetch back ((closedBands stream.raw).map (packetBand encode)) last_ core.blocks ticks ∧
    MarginRun v read c.point e.point rv.blocks (SiteBand.fuse stream.raw) core.blocks built estimate ∧
    Ranked v c.point e.point rv.blocks built result part.before.spans part.after.spans ∧
    ticks+estimate+58*columnPotential S T≤466*phaseWork+58*columnPotential S V+179*v.fresh.length+85710

theorem second_call (stream : PhaseStream patch arr phaseWork)
    (second : stream.Second v rv back rv') (h : FringeInput part rv v l r T)
    {read : GuardAccess} (access : read.Valid S V G K)
    (supply : HaveContacts fetch D encode) :
    ∃built time,SecondCall v c.point e.point rv.blocks read tab fetch back
      (packetStream encode stream.margins stream.raw) built time ∧ built <:+: rv'.blocks ∧
      VisitedSecond stream v rv back tab read fetch built rv'.blocks ∧
      time+58*columnPotential S T≤466*phaseWork+58*columnPotential S V+179*v.fresh.length+85710 := by
  obtain ⟨core,last_,lookup,steps,log,_,work,margins,spent⟩ := second
  have ready : ReadyPairs fetch D encode (closedBands stream.raw) :=
    fun f g _ => ⟨supply f,supply g⟩
  obtain ⟨ticks,run,bill⟩ := process_core log ready
  have cut (k : Shortcut) (mk : k∈G) := (h.cuts k mk).shrink (Set.Subset.rfl : upperClosure S⊆_) h.shrink
  have model := RoofSite.on_domains h.gp h.dis cut h.domain
  have clean := SiteBand.fuse_correct stream.tiling model
  have small : (closedBands stream.raw).Sublist (SiteBand.fuse stream.raw) := List.filter_sublist
  have width := live_cuts stream
  have charge := h.column_budget clean.tiling small width
  have both := h.column_budget clean.tiling (List.Sublist.refl _) width
  obtain ⟨exact_,cost,size⟩ := core_packets encode stream.raw
  obtain ⟨built,estimate,trace,within,used⟩ := margins read access
  obtain ⟨margin,fringe,paid⟩ := use_boundaries clean model h.width.le supply trace
  have len := stream.paid
  have short := SiteBand.fuse_length stream.raw
  unfold closedBands at charge size
  unfold volume at used
  have visits : VisitedSecond stream v rv back tab read fetch built rv'.blocks :=
    ⟨encode,core,last_,lookup,steps,ticks,estimate,log,run,trace,within,by omega⟩
  refine ⟨built,_,⟨core.blocks,(corePackets (stream.raw.map enc)).time+ticks,margin,
    ⟨last_,ticks,?_,rfl⟩,fringe,rfl⟩,within.restored.sub,visits,?_⟩
  · dsimp only [packetStream]
    rw [exact_]
    exact run
  omega

end DCH.Merger.Physical.PaperReplace.EqualityIndex
