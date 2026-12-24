module

public import DCH.Merger.CreateTapeSources
public import DCH.Merger.Machine.CreateTapeAddress
import Mathlib.Tactic

/-! The label of each jumped input is obtained from the very addresses used to fetch its payload. The two cutting-point labels are read at reached cut records. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open EqualityIndex Cslib.Algorithms.Lean
open Set ApplyShortcuts ShortcutRuns
open scoped Classical


namespace ClipAccess
variable {heap : Storage} {root : ℕ} {xs pre post mid : List Cell} {u w : Cell}
  {p : Point} {get : Point → EdgeNames} {T : Finset Point} {H : Finset Shortcut}
  {old : List CutGuard} {g : CutGuard}

open CreateShortcuts
variable {labels : List EdgeNames} {ps ys : List Point} {K : Finset Shortcut}

def sampleName (heap : Storage) (root : ℕ) (get : Point → EdgeNames) (g : CutGuard) (p : Point) : EdgeNames :=
  let i := anchor heap root get true (facePoint g.cut g.lo)
  let j := anchor heap root get false (facePoint g.cut g.hi)
  if i.bind (payloadAt heap)=some p then atAddr heap i
  else if j.bind (payloadAt heap)=some p then atAddr heap j
  else atAddr heap (i.bind (fun a => follow heap a 1))

theorem sampled_payload {s : ShortcutRuns.Links} (m : p∈s.samples)
    (first : s.first≠some p) (last : s.last≠some p) : s.second=some p := by
  unfold ShortcutRuns.Links.samples at m
  split at m <;> grind

theorem Band.label (cut : Band xs pre mid post T g) (path : Thread heap root xs)
    (ord : sortedCells xs)
    (lower : NamesAt xs (facePoint g.cut g.lo) (get (facePoint g.cut g.lo)))
    (upper : NamesAt xs (facePoint g.cut g.hi) (get (facePoint g.cut g.hi)))
    (mem : p∈(samples heap root get g).samples) : NamesAt xs p (sampleName heap root get g p) := by
  obtain ⟨one,two⟩ := cut.addresses path ord lower upper
  unfold sampleName
  dsimp only
  split
  · exact one.names path ord ‹_›
  rename_i first
  split
  · exact two.names path ord ‹_›
  rename_i last
  apply (one.next path).names path ord
  have second := sampled_payload mem first last
  simp only [samples] at second
  obtain ⟨a,ha,run⟩ := Option.bind_eq_some_iff.mp second
  obtain ⟨b,hb,read⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨q,hq,ok⟩ := Option.bind_eq_some_iff.mp read
  split at ok
  · simpa only [ha,Option.bind_some,hb,hq] using ok
  · cases ok

/-- Stored cutting-point incidences suffice even for an old extent
reaching beyond both ends of the replacement interval. -/
theorem Tags.jump_names (tag : Tags xs (UpperChain (discretize T H)) labels get)
    (path : Thread heap root xs) (points : xs.map Cell.point=UpperChain T)
    (eq : clippedRegion (upperClosure T) K=clippedRegion (upperClosure T) H)
    (index : Extents T K old) (active : ∀k∈K,k.effective T) (m : g∈old)
    (mem : p∈(samples heap root get g).samples) : NamesAt xs p (sampleName heap root get g p) := by
  have ord : sortedCells xs := (List.pairwise_map (f:=Cell.point) (R:=fun a b : Point => a.1<b.1)).mp
    (show Sorted (xs.map Cell.point) from points.symm ▸ upperChain_increasing T)
  have live := (index.members _).mpr ⟨g,m,rfl⟩
  have read_ (x) (tip : x=g.lo ∨ x=g.hi) :
      NamesAt xs (facePoint g.cut x) (get (facePoint g.cut x)) := by
    have vertex := at_face index index.separate m (Tape.tip_iff.mpr ⟨x,tip,rfl⟩)
    apply tag.matchesAt
    simpa only [mem_upperChain,upperVertices,discretize_exact,ClippedChain,eq] using vertex
  obtain ⟨pre,mid,post,cut⟩ := cut_band points (active _ live) (index.geometry _ m)
  exact cut.label path ord (read_ _ (.inl rfl)) (read_ _ (.inr rfl)) mem

end ClipAccess

end DCH.Merger.Physical.PaperReplace
