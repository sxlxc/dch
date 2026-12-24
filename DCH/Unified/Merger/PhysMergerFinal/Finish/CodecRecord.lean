module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecSnapshot
import Mathlib.Tactic

/-! Copy the pivot and root into a private bank before collecting the deep damage snapshot. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open DisjointCoreFront SpineFront CutList
variable {b flip : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params}

open ArchivePath TaggedLane
variable {start : State} {owner : TaggedPoint → Word}

open DCH.JoinDelete.Physical (Directory)
open SymbolicApply
variable {D : Directory}

open Extract
variable {p : Point} {k : ℕ}

variable {idx : IncidentRec} {base outer extra patch z : Heap} {tab : IncidentTable}
  {s t : Full} {e : Option Endpoints}

open Crossing

def record := Routine.seq (arg 19) (rCopy (arg 0) (extraPort 2))
  (.seq (arg 19) (rCopy (arg 9) (extraPort 31)) (RegisterMap.program (Crossing.snapshot.toRoutine 0) extraPort))

variable {s : FrontMem}

set_option maxRecDepth 4096 in
theorem record_runs (inside : Inside root I J K G u b false p pkt h g x a lo hi)
    (sp : Split s.heap g f) (ptr : s.reg (arg 0) = .ptr (u p)) (top : s.reg (arg 9) = .ptr root) :
    ∃ t, record.Runs s t 68 s.size ∧ frontBase t = frontBase s ∧
      Snapshot x lo a.pivot hi root (extraState t).reg := by
  let v := s.put (extraPort 2) (s.reg (arg 0))
  let w := v.put (extraPort 31) (v.reg (arg 9))
  have pos : (extraState w).reg 2 = .ptr (u p) := by
    change w.reg (extraPort 2) = _
    simp [w,v,Store.put,extraPort.injective.ne (show (2:Port) ≠ 31 by decide),ptr]
  have hd : (extraState w).reg 31 = .ptr root := by
    change w.reg (extraPort 31) = _
    simp [w,v,Store.put,arg,extra_off,show s.reg (Fin.castAdd 124 (main 9)) = _ from top]
  obtain ⟨z,run,hp,snap⟩ := inside.snapshot sp pos hd
  have go := RegisterMap.runs _ extraPort w.reg run
  unfold extraState at go
  rw [RegisterMap.store_gather] at go
  let t := RegisterMap.store extraPort w.reg z
  have eq : extraState t = z := RegisterMap.gather_store ..
  refine ⟨t,(Routine.seq_runs (arg 19) (rCopy_runs s (arg 0) (extraPort 2))
    (Routine.seq_runs (arg 19) (rCopy_runs v (arg 9) (extraPort 31)) go)).mono le_rfl
    (max_le le_rfl (max_le le_rfl le_rfl)),?_,by rw [eq];exact snap⟩
  have reg (i : Fin (140+R_win)) : t.reg (Fin.castAdd 124 i) = w.reg (Fin.castAdd 124 i) := by
    unfold t RegisterMap.store
    exact RegisterMap.outside extraPort w.reg z.reg (fun j => (extra_off i j).symm)
  have same : (frontBase t).reg = (frontBase s).reg := by
    funext i
    exact (reg i).trans (by simp [w,v,Store.put,extra_off];rfl)
  exact (Store.mk.injEq ..).mpr ⟨same,hp⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
