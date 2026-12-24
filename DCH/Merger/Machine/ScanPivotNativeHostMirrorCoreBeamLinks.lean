module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBeamEdge
import Mathlib.Tactic

/-! Orient a scan using real predecessor and successor fields of the stitched clipped chain. At the last vertex the nil successor represents the singleton edge. -/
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

def outgoing (loc : Point→ℕ) (L : List Point) (idx : ℕ) := name (L[idx]?.map loc)

theorem links (th : Thread h L loc) (lt : idx<L.length) :
    read h (loc L[idx]) 6=some (outgoing loc L (idx+1)) ∧
    ∀pos : 0 < idx,read h (loc L[idx]) 1=some (.ptr (loc (L[idx-1]'(by omega)))) := by
  have eq := List.take_append_drop idx L
  rw [List.drop_eq_getElem_cons lt] at eq
  have path := th.paths
  rw [←eq,List.map_append,List.map_cons] at path
  obtain ⟨a,b⟩ := path.guards
  refine ⟨by simpa [outgoing,List.head?_map,List.head?_drop] using b,?_⟩
  intro pos
  cases idx with
  | zero => contradiction
  | succ k =>
    rw [List.take_succ_eq_append_getElem (by omega : k<L.length)] at a
    rw [List.map_append,List.getLast?_append] at a
    simpa [name] using a

def nextColumn : Code := .seq (load 145 6 146) <| .branch (.equal 146 5)
  (assign (.copy 145 146)) (assign (.copy 146 146))

theorem next_column (th : Thread s.heap L loc) (lt : idx<L.length)
    (ptr : s.reg 145=.ptr (loc L[idx])) (nil_ : s.reg 5=.nil) :
    ∃t,nextColumn.exec s=some t ∧ t.heap=s.heap ∧ t.reg 146=.ptr (loc (edgeAt L idx lt).r) ∧
      ∀j : Reg,j≠146 → t.reg j=s.reg j := by
  let a := outgoing loc L (idx+1)
  let u := s.put 146 a
  have one : (load 145 6 146 : Code).exec s=some u := read_exec ptr (links th lt).1
  let target := Word.ptr (loc (edgeAt L idx lt).r)
  refine ⟨u.put 146 target,?_,rfl,rfl,fun j ne =>
    (Function.update_of_ne ne ..).trans (Function.update_of_ne ne ..)⟩
  simp only [nextColumn,Script.exec,one,Option.bind_some]
  by_cases more : idx+1<L.length
  · have ret : a=target := by simp [a,outgoing,target,edgeAt,List.getElem?_eq_getElem more,
      min_eq_left (by omega : idx+1≤L.length-1),name]
    have no : (Comparison.equal 146 5).target u=some false := by
      simp [Comparison.target,u,Store.put,Function.update,nil_,ret,target]
    rw [no]
    simp [assign,Script.exec,Atom.exec,Assignment.eval,u,Store.put,Function.update,ret]
  have off : a=.nil := by unfold a outgoing;rw [List.getElem?_eq_none (by omega : L.length ≤ idx+1)];rfl
  have stop : (Comparison.equal 146 5).target u=some true := by
    simp [Comparison.target,u,Store.put,Function.update,nil_,off]
  have same : target=.ptr (loc L[idx]) := by
    simp [target,edgeAt,show min (idx+1) (L.length-1)=idx by omega]
  rw [stop]
  simp [assign,Script.exec,Atom.exec,Assignment.eval,u,Store.put,Function.update,ptr,same]

theorem move_link (th : Thread h L loc) (dir : Bool) (way : cur.backward=(!dir)) (pos : 0<cur.size)
    (more : 0<(cur.advance pos).size) :
    read h (loc (cur.head pos).l) (if dir then 6 else 1)=
      some (.ptr (loc ((cur.advance pos).head more).l)) := by
  have idx := cur.position_lt pos
  have limit := cur.bounded
  have eq := cur.step_size pos
  rw [cur.head_eq pos,(cur.advance pos).head_eq more]
  simp only [edgeAt]
  cases dir
  · have dec : 0<cur.position 0 := by unfold EdgeCursor.position EdgeCursor.size at *;simp [way] at *;omega
    have next : (cur.advance pos).position 0=cur.position 0-1 := by
      simp [EdgeCursor.position,EdgeCursor.advance,way]
    simp only [Bool.false_eq_true,↓reduceIte,next]
    exact (links th idx).2 dec
  have inc : cur.position 0+1<L.length := by unfold EdgeCursor.position EdgeCursor.size at *;simp [way] at *;omega
  have next : (cur.advance pos).position 0=cur.position 0+1 := by
    simp [EdgeCursor.position,EdgeCursor.advance,way]
  simp only [↓reduceIte,next]
  simpa [outgoing,List.getElem?_eq_getElem inc,name] using (links th idx).1

end Beam

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
