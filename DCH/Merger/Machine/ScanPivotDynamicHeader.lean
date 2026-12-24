module

public import DCH.Merger.Machine.ScanPivotDynamicTraverse
import Mathlib.Tactic

/-! Produce all four header pointers from the two tree digits and the inserted packet. The only variable component in the setup time is a single pass over the packet for its tail. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical

namespace Gaps
open Dynamic
open ProbeTree.Replay

variable {S T : Finset Point} {G : Finset Shortcut} {p q : SiteEnd S T G}
  {s : PayloadState S} {heap : Storage} {loc : Point → ℕ}
  {xs : List ℕ} {f : PayloadQuery s p q} {z : Joined Ptr} {a b : ℕ} {start : Bool}

def address : Ptr → Option ℕ
  | .cell i => some i
  | _ => none

def header (z : Joined Ptr) : Header × ℕ :=
  let l := Ordinary.edge false z.left
  let r := Ordinary.edge false z.right
  let x := Ordinary.edge true z.left
  let y := Ordinary.edge true z.right
  (⟨(l.or (z.fresh.head?.or r)).bind address,(y.or (z.fresh.getLast?.or x)).bind address,
    x.bind address,r.bind address⟩,z.fresh.length+8)

theorem first (tree : Tower Ptr 0) : Ordinary.edge false tree=(items tree).head? := by
  rw [Ordinary.edge_spec,items,List.head?_map]

theorem last (tree : Tower Ptr 0) : Ordinary.edge true tree=(items tree).getLast? := by
  rw [Ordinary.edge_spec,show Dynamic.view true tree=_ from view_flip false tree,items,
    List.getLast?_eq_head?_reverse,←List.map_reverse,List.head?_map]

theorem header_ok (seq : z.rows=xs.map Ptr.cell) :
    (header z).1.Matches xs z.start z.stop := by
  have head (ys : List ℕ) : (ys.map Ptr.cell).head?.bind address=ys.head? := by
    rw [List.head?_map]
    cases ys.head? <;> rfl
  have tail (ys : List ℕ) : (ys.map Ptr.cell).getLast?.bind address=ys.getLast? := by
    rw [List.getLast?_map]
    cases ys.getLast? <;> rfl
  have left : (xs.take z.start).map Ptr.cell=items z.left := by
    rw [List.map_take,←seq,Joined.rows,List.append_assoc,Joined.start,List.take_left]
  have right : (xs.drop z.stop).map Ptr.cell=items z.right := by
    have len : z.stop=(items z.left++z.fresh).length := by
      rw [Joined.stop,Joined.start,List.length_append]
    rw [List.map_drop,←seq,Joined.rows,len,List.drop_left]
  have h := head xs
  have t := tail xs
  rw [←seq,Joined.rows,List.append_assoc,List.head?_append,List.head?_append] at h
  rw [←seq,Joined.rows,List.getLast?_append,List.getLast?_append] at t
  have l := tail (xs.take z.start)
  have r := head (xs.drop z.stop)
  rw [left] at l
  rw [right] at r
  rw [Header.Matches,header]
  simp only [first,last]
  exact ⟨h,t,l,r⟩

theorem charge (z : Joined Ptr) :
    (header z).2+z.saved+64*(z.stop-z.start)+28≤
      Dynamic.bank z.left+Dynamic.bank z.right+157*z.fresh.length+36 := by
  simp only [header,Joined.saved,Joined.stop]
  omega

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
