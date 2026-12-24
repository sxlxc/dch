module
public import DCH.Unified.Merger.SpineFront.OutsideData
public import DCH.Unified.Merger.DisjointCoreWindow.FenceSetup
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open FingerTree24Mut (Step)
open DisjointCoreTwoPhase
abbrev phase (v : FrontMem) := SearchBounds.phaseView (aux (frontBase v))
abbrev emitCell (i : Fin 35) := Fin.castAdd 124 (scratch (Handoff.cell i))

def blankBank : Step ((140+R_win)+124) 10 := .seqList [
  .clear (emitCell 10),.clear (emitCell 11),.clear (emitCell 12),.clear (emitCell 13),
  .clear (emitCell 14),.clear (emitCell 15),.clear (emitCell 16),.clear (emitCell 17)]

def EmptyBank (t : FrontMem) := ∀ i : Fin 10, i.val ≤ 7 →
  DisjointCoreTwoPhase.saved (phase t) (Emit.source i) = .nil

theorem blankBank_runs (s : FrontMem) :
    ∃ t, (blankBank.toRoutine (arg 19)).Runs s t 16 s.size ∧
      core (frontBase t) = core (frontBase s) ∧ EmptyBank t := by
  let t := (((((((s.put (emitCell 10) .nil).put (emitCell 11) .nil).put (emitCell 12) .nil).put
    (emitCell 13) .nil).put (emitCell 14) .nil).put (emitCell 15) .nil).put
    (emitCell 16) .nil).put (emitCell 17) .nil
  have ev : blankBank.exec s = some t := rfl
  refine ⟨t,(Step.sound _ _ ev).1.mono (by decide) le_rfl,(Store.mk.injEq ..).mpr ⟨?_,rfl⟩,?_⟩
  · funext i
    change t.reg (arg i) = s.reg (arg i)
    have off (j) : arg i ≠ emitCell j := fun e => ne_main i (Handoff.cell j) (Fin.ext (congrArg (@Fin.val ((140+R_win)+124)) e))
    simp [t,Store.put,off]
  intro i hi
  rw [Emit.source,phase,SearchBounds.read]
  change t.reg (emitCell ⟨10+i.val,_⟩) = _
  have eq : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  have inj (a b : Fin 35) : emitCell a = emitCell b ↔ a = b := by
    exact ⟨fun e => Handoff.cells.mp (scratch.injective (Fin.ext (congrArg (@Fin.val ((140+R_win)+124)) e))),congrArg _⟩
  rcases eq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp +decide [t,Store.put,inj]

def FrontSearch (t : FrontMem) (data : Data) (ext : Heap) :=
  ∀ d : WindowData, d.lane = data.lane → ∃ br : SearchBracket d, SearchBounds.Full br ∧
    br.Stored ext ∧ br.fence.cut ext = ext ∧
    DisjointCoreTwoPhase.saved (phase t) (Emit.source 4) = br.westWindow.loPtr ∧
    DisjointCoreTwoPhase.saved (phase t) (Emit.source 5) = br.westWindow.hiPtr ∧
    DisjointCoreTwoPhase.saved (phase t) (Emit.source 6) = br.eastWindow.loPtr ∧
    DisjointCoreTwoPhase.saved (phase t) (Emit.source 7) = br.eastWindow.hiPtr

theorem search {t : FrontMem} {data : Data} {ext : Heap} {J : Inputs} {G : Finset Point}
    (src : ∀ b, (data.lane b).map Loc.point = DisjointCore.source J G b)
    (tag : ∀ b, TaggedLane.Tagged ext (data.lane b) (data.jump b))
    (empty : EmptyBank t) : FrontSearch t data ext := by
  intro d eq
  obtain ⟨br,full,stored,cut⟩ := SearchBounds.full (d:=d) (h:=ext)
    (by rw [eq];exact src) (fun b => ⟨_,by rw [eq];exact tag b⟩)
  exact ⟨_,full,stored,cut,(empty 4 (by decide)).trans full.ll.symm,
    (empty 5 (by decide)).trans full.lh.symm,(empty 6 (by decide)).trans full.rl.symm,
    (empty 7 (by decide)).trans full.rh.symm⟩

end DCH.Unified.Merger.SpineFront
