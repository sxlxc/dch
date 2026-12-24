module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBeamAdjust
import Mathlib.Tactic

/-! From an aligned site endpoint to the exact successful shot. The supplied incident finger is the same predecessor found by the earlier site scan. -/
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
variable {lo hi : ℝ} {arr : AlignedArray L lo hi}

theorem align_exec {next : Word} (input : Input s node)
    (th : Thread s.heap L loc) (ordered : L.Pairwise fun a b => a.1<b.1)
    (stored : Direct.Junction.decode s.heap node=some (CandidateWindow.view row))
    (column_ : row.p.1=column lo hi dir) (inside : InnerSpan L (column lo hi dir))
    (cursor : AtRank L loc (arr.store.index (column lo hi dir)) (s.reg 145) next)
    (pos : 0<(arr.cursor (!dir)).size) :
    ∃t,(correct dir).exec s=some t ∧ Frame s t ∧
      t.reg 145=.ptr (loc (((arr.cursor (!dir)).head pos).l)) := by
  obtain ⟨adj,pay,_⟩ := direction stored dir
  have valid := arr.valid (column lo hi dir) (by
    cases dir
    · exact ⟨arr.width,le_rfl⟩
    · exact ⟨le_rfl,arr.width⟩)
  obtain ⟨positive,_⟩ := inner_index valid inside
  obtain ⟨lt,eq⟩ := leftmost ordered inside pos
  have ptr := finger cursor positive lt
  rw [EdgeCursor.head_eq]
  simp only [edgeAt]
  apply correct_exec input pay ptr (th.rows _ (List.getElem_mem _))
  · intro yes
    rw [column_] at yes
    rw [ite_eq_left yes] at eq
    have pos := inner_near valid inside lt yes.2
    have prev := (links th lt).2 pos
    simpa only [eq,Nat.sub_sub] using prev
  intro no
  rw [column_] at no
  rw [ite_eq_right no] at eq
  simp only [eq]

def castRay (dir : Bool) : Routine R F := .seq 5 ((correct dir).code 5) (shoot dir)

theorem cast_runs {next : Word} (input : Input s node)
    (th : Thread s.heap L loc) (ordered : L.Pairwise fun a b => a.1<b.1)
    (stored : Direct.Junction.decode s.heap node=some (CandidateWindow.view row))
    (column_ : row.p.1=column lo hi dir) (inside : InnerSpan L (column lo hi dir))
    (cursor : AtRank L loc (arr.store.index (column lo hi dir)) (s.reg 145) next)
    (found : (shootArray (row.probe dir) (arr.cursor (!dir))).point=some z)
    (single : Single L (row.probe dir) z) :
    let shot := shootArray (row.probe dir) (arr.cursor (!dir))
    ∃t,(castRay dir).Runs s t (900*shot.tests+910) s.size ∧ Frame s t ∧ Answer t loc shot.rest z := by
  obtain ⟨u,run,k,ptr⟩ := align_exec input th ordered stored column_ inside cursor (positive found)
  obtain ⟨t,tail,frame,ans⟩ := shoot_runs (k.retains input) (k.heap ▸ th) ordered (k.heap ▸ stored)
    rfl found single ptr
  have both := Routine.seq_runs 5 ((correct dir).sound 5 run).1 tail
  have bound := correct_cost dir
  have size : u.size=s.size := congrArg (fun h => h.keys.card) k.heap
  exact ⟨t,both.mono (by omega) (by simp [size]),k.trans frame,ans⟩

end Beam

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
