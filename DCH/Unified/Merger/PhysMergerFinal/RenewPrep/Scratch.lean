module
public import DCH.Unified.Merger.PhysMergerFinal.RenewPrep.Trim

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.RenewPrep
open PointerMachine HeapFrame DCH.Unified.JoinDelete
open TieBookWrapper (Heap Mem Split)
open SymbolicCreate MergerBands

/-- Archive endpoints, guard descriptors and gap-band records are borrowed
from the base heap. Every scan allocation belongs to the output blocks. -/
structure ScratchInput (high : Bool) (v m g b : Mem) (base : Heap) (w : Renew.Window)
    (vs : List DisjointCore.Loc) (kept : List DisjointCore.Cut) : Prop where
  lane : Lane base (v.reg 10) vs
  vertices : v.reg 0 = head vs (v.reg 10)
  points : w.vertices = vs.map DisjointCore.Loc.point
  markers : ∃ ps, Chain base (markerFields high base) 1 (m.reg 10) (m.reg 0) ps ∧ Points base ps w.markers
  guards : ∃ ps, Chain base guardRecord 1 (g.reg 10) (g.reg 0) ps ∧
    Guards base ps.reverse w.guards ∧ ps.reverse.map (· 0) = kept.map (Word.ptr ∘ DisjointCore.Cut.addr)
  gaps : Gaps.Bands base (b.reg 0) w.gaps

abbrev ScratchWidth := (16+16)+(16+16)
def scratchRoutine (high : Bool) : Routine ScratchWidth 10 :=
  Banks.join (Banks.join (scanForward laneRead 2) (scanForward (archiveRead high) 2) 8)
    (Banks.join (scan guardRecordRead 3) Gaps.routine 8) (Banks.right 16 16 8)

def scratchStore (v m g b : Fin 16 → Word) (h : Heap) : Store ScratchWidth 10 :=
  Banks.store (Banks.store v m h).reg (Banks.store g b h).reg h

def renewRegs (v m g b : Word) : Fin CreateRegs → Word :=
  fun i => if i = cInGuards then g else if i = cInMarkers then m
    else if i = cInVertices then v else if i = cInGaps then b else .nil

structure Scratch (w : Renew.Window) (base f h : Heap) (v m g b : Word) : Prop where
  parts : ∃ a, Split h a f ∧ Renew.Ready ⟨renewRegs v m g b,a ∪ base⟩ w base

def scratchCost (w : Renew.Window) :=
  32*w.vertices.length+32*w.markers.length+23*w.guards.length+29*w.gaps.length+29

end DCH.Unified.Merger.PhysMergerFinal.RenewPrep
