module

public import DCH.Hull.ChartSlotGroveConnect
public import DCH.Merger.Machine.ScanPivotNativeTrimStep
import Mathlib.Tactic

/-! Activation preserves the exact source view and turns it into a reusable native Replace state. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare
open PointerMachine Merger Merger.Physical Merger.Physical.BridgeCode FingerTree.Code
open Merger.Physical.SourceSplice
open scoped Classical

variable {h k : Storage} {w : Word} {ids xs : List ℕ}

open JoinDelete.Physical.ForkPath.Borrowed
open JoinDelete.Physical.ExtractorMove (Local)
open Merger.Physical.SharedHandle.Alignment (locate Item)
open Merger.Physical.SharedHandle.Creation (Ready)
open JoinDelete.Physical.ForkPath (Packet)
open JoinDelete.Physical.ForkPath.Borrowed.Compact
variable {D : JoinDelete.Physical.Directory} {s t : Local}
    {m : Memory} {dir l r i : ℕ} {A B : List Cell} {es : List Item}
    {I : Inputs} {p : Point} {d : Bool} {L : List Point} {loc : Point → ℕ}



theorem ready_active (source : Ready m I dir l r A B es)
    (old : Clean m.heap I (locate es)) :
    Clean (publicFields m.heap I (locate es)) I (locate es) := by
  intro q hq hidden
  have off : locate es q∉I.visible.map (locate es) := by
    intro hit
    obtain ⟨z,hz,id⟩ := List.mem_map.mp hit
    have hz_ := points_of_ready source (upperVertices_subset _ (mem_upperChain.mp hz))
    exact hidden (source.indexed.uniqueHandle _ hz_ _ (points_of_ready source hq) id ▸ hz)
  exact (PaperReplace.public_frame _ _ _ _ _ (.inl off)).trans (old q hq hidden)

theorem activate (s : Local) (source : Ready m I dir l r A B es) (same : m.heap=s.heap)
    (old : Clean m.heap I (locate es)) (bases : BasesFrom D A B)
    (ns : Pointers s.heap (s.reg 2) ids (I.visible.map (locate es)))
    (apart : ids.Disjoint (I.visible.map (locate es))) :
    ∃u,setLinks.Runs s u (36*I.visible.length+45) s.size ∧
      u.heap=publicFields m.heap I (locate es) ∧
      Ready ⟨m.regs,u.heap⟩ I dir l r A B es ∧
      Stored D dir l r A B I (locate es) u.heap := by
  have mem (q) (hq : q∈I.visible) := points_of_ready source (upperVertices_subset _ (mem_upperChain.mp hq))
  have distinct : I.visible.Nodup := (upperChain_increasing I.points).imp (fun h e => h.ne (congrArg Prod.fst e))
  have unique := distinct.map_on (f:=locate es) fun x hx y hy => source.indexed.uniqueHandle _ (mem x hx) _ (mem y hy)
  have live (a) (ha : a∈I.visible.map (locate es)) : a∈s.heap.keys := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha
    rw [←same]
    exact SharedHandle.Retained.read_live (source.indexed.refs _ (mem _ hq)).2.2.1
  obtain ⟨u,step,heap,inc,dbl,mark⟩ :=
    setLinks_runs s (same ▸ ready_members source) unique live ns apart
  rw [←same] at heap
  rw [heap] at mark
  have revised : Ready ⟨m.regs,u.heap⟩ I dir l r A B es := by
    rw [heap];exact PaperReplace.ready_initialized source mark
  exact ⟨u,step,heap,revised,⟨⟨m.regs,revised.indexed⟩,bases,dbl,inc⟩,heap.symm ▸ ready_active source old⟩

theorem protect {row : Fin 9 → Word} (lk : h.lookup i=some row) (off : i∉I.visible.map loc) :
    (publicFields h I loc).lookup i=some row := by
  have fields (f : Fin 9) : FingerTree.Code.read (publicFields h I loc) i f=some (row f) := by
    rw [PaperReplace.public_frame _ _ _ _ _ (.inl off)]
    simp [FingerTree.Code.read,lk]
  obtain ⟨actual,at_,_⟩ := fetch (fields 0)
  have eq : actual=row := funext fun f => by simpa [FingerTree.Code.read,at_] using fields f
  exact eq ▸ at_


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare
