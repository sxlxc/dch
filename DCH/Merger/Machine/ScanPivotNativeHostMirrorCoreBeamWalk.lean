module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBeamAdvance
import Mathlib.Tactic

/-! Ray shooting on a physical clipped chain. A successful reference shot guarantees termination before leaving the supplied interval. The run returns the same hit and both incident endpoint pointers. -/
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

def scanning (dir : Bool) : Routine R F :=
  .repeatWhile (.equal 162 19) 5 ((stride dir).code 5)

def shoot (dir : Bool) : Routine R F := .seq 5 ((inspect dir).code 5) (scanning dir)

def Answer (s : Mem) (loc : Point→ℕ) (cur : EdgeCursor L) (p : Point) :=
  Nonempty (Output s p 159 160 161) ∧ s.reg 162=.scalar 1 ∧
    ∃h : 0<cur.size,s.reg 145=.ptr (loc (cur.head h).l) ∧ s.reg 146=.ptr (loc (cur.head h).r)

def Single (L : List Point) (r : Probe) (z : Point) :=
  ∀p,r.On p → Graph (edges L) p → p=z

theorem scan_runs {s : Mem} {cur : EdgeCursor L} (input : Input s node) (th : Thread s.heap L loc)
    (ordered : L.Pairwise fun a b => a.1<b.1)
    (stored : Direct.Junction.decode s.heap node=some (CandidateWindow.view row))
    (way : cur.backward=(!dir)) (pos : 0<cur.size)
    (ptr : s.reg 145=.ptr (loc (cur.head pos).l)) (next : s.reg 146=.ptr (loc (cur.head pos).r))
    (reply : responds s (row.probe dir) (cur.head pos) (hit (row.probe dir) (.edge (cur.head pos))))
    (found : (shootArray (row.probe dir) cur).point=some z)
    (single : Single L (row.probe dir) z) :
    let shot := shootArray (row.probe dir) cur
    ∃t,(scanning dir).Runs s t (900*shot.tests) s.size ∧ Frame s t ∧ Answer t loc shot.rest z := by
  cases result : hit (row.probe dir) (.edge (cur.head pos)) with
  | some p =>
    rw [result] at reply
    obtain ⟨done_,q,out,on_,ray⟩ := reply
    have mem : cur.head pos∈edges L := by rw [cur.head_eq,←edges_get];exact List.getElem_mem _
    have eq : q=z := single q ray ⟨_,mem,on_⟩
    subst q
    have end_ : (Comparison.equal 162 19).target s=some false := by norm_num [Comparison.target,done_,input.zero]
    rw [shot_hit pos result]
    exact ⟨s,(Routine.while_done (reg:=5) end_).mono (by norm_num) le_rfl,
      ⟨rfl,fun _ _ => rfl⟩,out,done_,pos,ptr,next⟩
  | none =>
    rw [result] at reply
    change s.reg 162=.scalar 0 at reply
    have active : (Comparison.equal 162 19).target s=some true := by simp [Comparison.target,reply,input.zero]
    rw [shot_miss pos result] at found ⊢
    have more := positive (cur:=cur.advance pos) found
    obtain ⟨u,run,frame,lo,hi,res⟩ := stride_exec input th ordered stored way pos ptr more
    have way' : (cur.advance pos).backward=(!dir) := by simp [EdgeCursor.advance,way];split <;> rfl
    obtain ⟨t,tail,kept,ans⟩ := scan_runs (frame.retains input) (frame.heap ▸ th) ordered (frame.heap ▸ stored)
      way' more lo hi res found single
    have whole := Routine.while_step active ((stride dir).sound 5 run).1 tail
    have cost := stride_bound dir
    have size : u.size=s.size := congrArg (fun h => h.keys.card) frame.heap
    exact ⟨t,whole.mono (by dsimp only;omega) (by simp [size]),frame.trans kept,ans⟩
termination_by cur.size
decreasing_by have := cur.step_size pos;omega

theorem shoot_runs (input : Input s node) (th : Thread s.heap L loc)
    (ordered : L.Pairwise fun a b => a.1<b.1)
    (stored : Direct.Junction.decode s.heap node=some (CandidateWindow.view row))
    (way : cur.backward=(!dir)) (found : (shootArray (row.probe dir) cur).point=some z)
    (single : Single L (row.probe dir) z)
    (ptr : s.reg 145=.ptr (loc (cur.head (positive found)).l)) :
    let shot := shootArray (row.probe dir) cur
    ∃t,(shoot dir).Runs s t (900*shot.tests+890) s.size ∧ Frame s t ∧ Answer t loc shot.rest z := by
  obtain ⟨u,run,frame,lo,hi,res⟩ := inspect_exec dir input th ordered stored (positive found) ptr
  obtain ⟨t,tail,kept,ans⟩ := scan_runs (frame.retains input) (frame.heap ▸ th) ordered (frame.heap ▸ stored)
    way (positive found) lo hi res found single
  have whole := Routine.seq_runs 5 ((inspect dir).sound 5 run).1 tail
  have cost : (inspect dir).cost≤880 := by cases dir <;> decide
  have size : u.size=s.size := congrArg (fun h => h.keys.card) frame.heap
  exact ⟨t,whole.mono (by omega) (by simp [size]),frame.trans kept,ans⟩

end Beam

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
