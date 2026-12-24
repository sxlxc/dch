module
public import DCH.Unified.Merger.DisjointCoreWindow.Attach
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

def finishLane (flip : Bool) : Routine 35 10 :=
  if flip then .skip _ _ else linkPacket.toRoutine 8

def finishLaneRoutine (flip : Bool) : Routine R_win 10 := ((finishLane flip).bank 89).bank spare

structure LinkedRows (D : Directory) (b flip : Bool) (xs : List Point) (a : Anchors)
    (lo hi : Loc) (u : IncidentRec) (h f : Heap) (s t : Wide) : Prop where
  size : t.heap.keys = s.heap.keys
  regs : ∀ j : Fin 35, j ≠ 6 → j ≠ 7 → t.reg j = s.reg j
  result : if flip then s = t ∧ ∃ q, h.lookup a.pivot.node = some q ∧
    Split t.heap (lowerRows h a.pivot q) f ∧ PivotRows (lowerAnchors a) u (lowerRows h a.pivot q)
    else Attached D b xs lo hi (stripped a u h) f s t

variable {D : Directory} {b flip : Bool} {xs : List Point} {s t : Wide}
  {a : Anchors} {u : IncidentRec} {h f : Heap} {lo hi : Loc}

theorem finishLane_runs (made : EditedRows D xs flip a u h f s t) (side : a.pivot.side = b)
    (dis : h.Disjoint f) (left : (pins lo).live (stripped a u h))
    (right : (pins hi).live (stripped a u h))
    (src : (pins lo).atPorts t 22 17) (dst : (pins hi).atPorts t 23 18) :
    ∃ z, (finishLane flip).Runs t z 20 t.size ∧ LinkedRows D b flip xs a lo hi u h f t z := by
  subst b
  cases flip
  · have apart : (stripped a u h).Disjoint f :=
      rows_disjoint_erase_left (rows_disjoint_erase_left (rows_disjoint_erase_left
        (rows_disjoint_erase_left dis)))
    obtain ⟨z,run,out,keys,keep⟩ := attach_runs
      (show Replaced D xs a u h f s t from made.result) apart left right src dst
    exact ⟨z,run,keys,keep,out⟩
  obtain ⟨q,rd,sp,piv,_⟩ := made.result
  exact ⟨t,(Routine.skip_runs t).mono (by decide) le_rfl,rfl,fun _ _ _ => rfl,rfl,q,rd,sp,piv⟩

theorem finishLaneRoutine_runs {v : Store R_win 10}
    (made : EditedRows D xs flip a u h f s (mainBank v)) (side : a.pivot.side = b)
    (dis : h.Disjoint f) (left : (pins lo).live (stripped a u h))
    (right : (pins hi).live (stripped a u h))
    (src : (pins lo).atPorts (mainBank v) 22 17) (dst : (pins hi).atPorts (mainBank v) 23 18) :
    ∃ t, (finishLaneRoutine flip).Runs v t 20 v.size ∧
      LinkedRows D b flip xs a lo hi u h f (mainBank v) (mainBank t) ∧
      (detailBank t).reg = (detailBank v).reg := by
  obtain ⟨y,go,out⟩ := finishLane_runs made side dis left right src dst
  let extra := (detailBank v).reg
  have run := (finishLane flip).bank_runs extra go
  rw [show (mainBank v).extend extra = windowBank v from Store.extend_base (R:=35) (K:=89) _] at run
  let ext := v.extra (R:=124) (K:=spare)
  have call := ((finishLane flip).bank 89).bank_runs ext run
  rw [show (windowBank v).extend ext = v from Store.extend_base _] at call
  refine ⟨_,call,?_,?_⟩
  · unfold mainBank leftStore windowBank
    rw [Store.base_extend,Store.base_extend];exact out
  unfold detailBank rightStore windowBank
  rw [Store.base_extend]
  funext i
  exact MergerBands.Banks.right_reg y.reg extra y.heap i

end DCH.Unified.Merger.DisjointCoreWindow
