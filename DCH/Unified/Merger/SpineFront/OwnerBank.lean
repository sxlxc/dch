module
public import DCH.Unified.Merger.SpineFront.ArchivePins
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open Crossing ArchivePath
abbrev FrontMem := Store ((140+R_win)+124) 10
abbrev frontBase (s : FrontMem) := s.base (R:=140+R_win) (K:=124)
abbrev arg (i : Fin 140) := Fin.castAdd 124 (main i)
def extraPort : Port ↪ Fin ((140+R_win)+124) where
  toFun i := Fin.natAdd (140+R_win) i
  inj' := by intro i j e;exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))

abbrev extraState (s : FrontMem) := RegisterMap.gather extraPort s

theorem extra_off (i : Fin (140+R_win)) (j : Port) : Fin.castAdd 124 i ≠ extraPort j := by
  intro e
  have : i.val = 140+R_win+j.val := congrArg Fin.val e
  omega

def takeSnapshot := Routine.seq (arg 19) (rCopy (arg 2) (extraPort 2))
  (.seq (arg 19) (rCopy (arg 31) (extraPort 31)) (RegisterMap.program (snapshot.toRoutine 0) extraPort))

variable {x : Data} {base g h f : Heap} {root : ℕ} {tab : IncidentTable}
  {a : Anchors} {lo hi : Loc} {b : Bool} {s : FrontMem} {I : Inputs} {K : Finset Point} {u : Name}

set_option maxRecDepth 4096 in
theorem takeSnapshot_runs (live : ViewGraph x root base g tab) (ov : SpineOverlay x g h)
    (logic : Logical x I K u) (near : DisjointCoreFront.Neighbors x b a lo hi)
    (sp : Split s.heap h f) (ptr : s.reg (arg 2) = .ptr a.pivot.addr) (top : s.reg (arg 31) = .ptr root) :
    ∃ t, takeSnapshot.Runs s t 68 s.size ∧ frontBase t = frontBase s ∧
      (extraState t).reg 4 = .ptr a.pivot.cache ∧ (extraState t).reg 9 = .ptr (tab a.pivot).addr ∧ Snapshot x lo a.pivot hi root (extraState t).reg := by
  let v := s.put (extraPort 2) (s.reg (arg 2))
  let w := v.put (extraPort 31) (v.reg (arg 31))
  have pos : (extraState w).reg 2 = .ptr a.pivot.addr := by
    change w.reg (extraPort 2) = _
    simp [w,v,Store.put,extraPort.injective.ne (show (2:Port) ≠ 31 by decide),ptr]
  have hd : (extraState w).reg 31 = .ptr root := by
    change w.reg (extraPort 31) = _
    simp [w,v,Store.put,arg,extra_off,show s.reg (Fin.castAdd 124 (main 31)) = _ from top]
  obtain ⟨z,run,hp,cache,idx,snap⟩ := snapshot_runs live ov logic near sp pos hd
  have go := RegisterMap.runs _ extraPort w.reg run
  unfold extraState at go
  rw [RegisterMap.store_gather] at go
  let t := RegisterMap.store extraPort w.reg z
  have eq : extraState t = z := RegisterMap.gather_store ..
  refine ⟨t,(Routine.seq_runs (arg 19) (rCopy_runs s (arg 2) (extraPort 2))
    (Routine.seq_runs (arg 19) (rCopy_runs v (arg 31) (extraPort 31)) go)).mono le_rfl
    (max_le le_rfl (max_le le_rfl le_rfl)),?_,by rw [eq];exact cache,by rw [eq];exact idx,by rw [eq];exact snap⟩
  have reg (i : Fin (140+R_win)) : t.reg (Fin.castAdd 124 i) = w.reg (Fin.castAdd 124 i) := by
    unfold t RegisterMap.store
    exact RegisterMap.outside extraPort w.reg z.reg (fun j => (extra_off i j).symm)
  have same : (frontBase t).reg = (frontBase s).reg := by
    funext i
    exact (reg i).trans (by simp [w,v,Store.put,extra_off];rfl)
  exact (Store.mk.injEq ..).mpr ⟨same,hp⟩

theorem extra_extend (y : Full) (w : FrontMem) :
    (extraState (y.extend (w.extra (R:=140+R_win) (K:=124)))).reg = (extraState w).reg := by
  funext i
  change (y.extend _).reg (Fin.natAdd (140+R_win) i) = _
  simp only [Store.extend,Fin.addCases_right,Store.extra]
  rfl

end DCH.Unified.Merger.SpineFront
