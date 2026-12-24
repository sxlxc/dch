module
public import DCH.Unified.Merger.DisjointCoreWindow.HistoricalCursor
public import DCH.Unified.Merger.DisjointCoreWindow.CursorHandoff
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow.Cursor
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open Overlay DisjointCoreTwoPhase
variable {S V T : Finset Point} {H : Finset Shortcut} {τ : Params} {lane : List Loc}
  {band : SiteBand S V H} {z : SiteData} {s : ArchivePath.State} {h f : Heap} {p q next : Word}

def bandEnds (lane : List Loc) (T : Finset Point) (band : SiteBand S V H) : Ends :=
  let (pre,vs,post) := openingSlice T lane band.lo band.hi
  ⟨first (vs ++ post),last (pre ++ vs),last pre,first post⟩

theorem band_slice (lane : List Loc) (T : Finset Point) (band : SiteBand S V H) :
    let a := bandEnds lane T band
    Slice lane a.head a.tail a.west a.east := by
  let w := sharpWindow (UpperChain T) (upperChain_increasing T) band.lo band.hi
  let n := w.before.length
  let k := w.middle.length + 1
  exact ⟨lane.take n,(lane.drop n).take k,(lane.drop n).drop k,
    by rw [List.append_assoc,List.take_append_drop,List.take_append_drop],rfl,rfl,rfl,rfl⟩

theorem band_points (chain : lane.map (Loc.eval τ) = UpperChain T) (band : SiteBand S V H) :
    let w := sharpWindow (UpperChain T) (upperChain_increasing T) band.lo band.hi
    let n := w.before.length
    let k := w.middle.length + 1
    let (pre,vs,post) := openingSlice T lane band.lo band.hi
    pre.map (Loc.eval τ) = (UpperChain T).take n ∧
    vs.map (Loc.eval τ) = ((UpperChain T).drop n).take k ∧
    post.map (Loc.eval τ) = ((UpperChain T).drop n).drop k := by
  simp only [openingSlice,List.map_take,List.map_drop,chain,and_self]

theorem stops (pub : Installed h z next (bandEnds lane T band)) :
    OpeningStops h lane T band z := by
  obtain ⟨_,_,rows⟩ := pub
  intro back _
  have west : h.lookup (DisjointCoreFront.boundary z true).addr = _ := rows.hi
  have east : h.lookup (DisjointCoreFront.boundary z false).addr = _ := rows.lo
  cases back
  · simp only [DisjointCoreTwoPhase.field,rows.site,Bool.false_eq_true,ite_false,east]
    exact ⟨rfl,rfl⟩
  simp only [DisjointCoreTwoPhase.field,rows.site,ite_true,west]
  exact ⟨rfl,rfl⟩

def BandRegisters (s : ArchivePath.State) (lane : List Loc) (T : Finset Point)
    (band : SiteBand S V H) :=
  let a := bandEnds lane T band
  s.reg 2 = a.head ∧ s.reg 3 = a.tail ∧ s.reg 22 = a.west ∧ s.reg 23 = a.east

/-- Publish a band-specific range in the header and both bound rows. -/
theorem publish_band (part : Split s.heap h f) (cur : s.reg 4 = .ptr z.addr)
    (rd : At h z p q next .nil .nil .nil .nil) (nd : (keys z).Nodup)
    (regs : BandRegisters s lane T band) :
    ∃ t g, publish.exec s = some t ∧ Split t.heap g f ∧ g.keys = h.keys ∧
      OpeningStops t.heap lane T band z ∧ (∀ i ∉ keys z, g.lookup i = h.lookup i) ∧
      Keep s t ∧ t.reg 4 = next := by
  obtain ⟨t,g,run,sp,eq,placed,away,keep,last⟩ := publish_exec part cur rd nd
  obtain ⟨a,b,c,d⟩ := regs
  rw [a,b,c,d] at placed
  exact ⟨t,g,run,sp,eq,stops (next:=next)
    ⟨p,q,sp.read placed.site,sp.read placed.lo,sp.read placed.hi⟩,away,keep,last⟩

end DCH.Unified.Merger.DisjointCoreWindow.Cursor
