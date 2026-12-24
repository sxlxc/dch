module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBeamInspect
import Mathlib.Tactic

/-! Advance in the prescribed direction after a miss. The machine overwrites the current left endpoint with one predecessor or successor read. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

namespace Beam
open HullScan Set

variable {r : Probe} {e : Edge} {p q z : Point} {a b : HPoint} {u v x y c : ℝ}
variable {s t w : Mem}
open Shadow EqualityIndex
variable {adj : Option Point} {right : Bool}
variable {X : Finset Point} {row : SiteInput X} {node i j : ℕ}
variable {L : List Point} {loc : Point→ℕ} {idx : ℕ} {cur : EdgeCursor L} {h : Storage}
variable {dir : Bool}

def stride (dir : Bool) : Code := .seq (load 145 (if dir then 6 else 1) 145) (inspect dir)

theorem stride_exec (input : Input s node) (th : Thread s.heap L loc)
    (ordered : L.Pairwise fun a b => a.1<b.1)
    (stored : Direct.Junction.decode s.heap node=some (CandidateWindow.view row))
    (way : cur.backward=(!dir)) (pos : 0<cur.size)
    (ptr : s.reg 145=.ptr (loc (cur.head pos).l)) (more : 0<(cur.advance pos).size) :
    let next := (cur.advance pos).head more
    ∃t,(stride dir).exec s=some t ∧ Frame s t ∧ t.reg 145=.ptr (loc next.l) ∧
      t.reg 146=.ptr (loc next.r) ∧ responds t (row.probe dir) next (hit (row.probe dir) (.edge next)) := by
  let u := s.put 145 (.ptr (loc ((cur.advance pos).head more).l))
  have one : (load 145 (if dir then 6 else 1) 145 : Code).exec s=some u :=
    read_exec ptr (move_link th dir way pos more)
  have keep : Frame s u := by
    refine ⟨rfl,?_⟩
    intro j m
    exact Function.update_of_ne (by intro eq;subst j;exact (by decide : ¬((145:Reg).val<143 ∨
      (145:Reg)=144 ∨ (145:Reg)=147 ∨ (145:Reg)=148 ∨ (145:Reg)=149)) m : j≠145) ..
  obtain ⟨t,two,k,a,b,ret⟩ := inspect_exec (s:=u) dir (keep.retains input) th ordered stored more rfl
  exact ⟨t,by simp only [stride,Script.exec,one,two,Option.bind_some],keep.trans k,a,b,ret⟩

theorem stride_bound (dir : Bool) : (stride dir).cost≤890 := by cases dir <;> decide

theorem positive (found : (shootArray r cur).point=some z) : 0<cur.size := by
  by_contra no
  rw [shootArray,dite_eq_right no] at found
  contradiction

theorem shot_miss (pos : 0<cur.size) (miss : hit r (.edge (cur.head pos))=none) :
    shootArray r cur={shootArray r (cur.advance pos) with tests:=(shootArray r (cur.advance pos)).tests+1} := by
  rw [shootArray,dite_eq_left pos,miss]

theorem shot_hit (pos : 0<cur.size) (yes : hit r (.edge (cur.head pos))=some p) :
    shootArray r cur=⟨some p,cur,1⟩ := by
  rw [shootArray,dite_eq_left pos,yes]

end Beam

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
