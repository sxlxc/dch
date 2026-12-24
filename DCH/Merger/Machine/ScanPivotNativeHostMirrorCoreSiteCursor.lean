module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreWindowProject
import Mathlib.Tactic

/-! Represent an array cut by the two incident linked rows, retaining both fingers when the child contains zero keys. The rank is a proof index and never a machine argument. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

open Reestablish

def AtRank (L : List Point) (loc : Point→ℕ) (n : ℕ) (previous following : Word) :=
  ∃P Q,L=P++Q ∧ P.length=n ∧ previous=name (P.getLast?.map loc) ∧ following=wingEnd loc Q

theorem Found.initial {s L loc x lo hi} {c : Reestablish.Cursor L x}
    (found : Found s L (c.collect lo hi) loc) (arr : ColumnArray L) (edges : Edges s arr lo hi)
    (sorted : L.Pairwise fun p q => p.1<q.1) (mid : x∈Set.Icc lo hi)
    (left : InnerSpan L lo) (valid : arr.Valid lo) :
    AtRank L loc arr.keys.first (.ptr edges.i) (.ptr edges.j) := by
  obtain ⟨P,Q,repr,prev,_,l,r,m,_⟩ := c.collect_spec mid sorted
  have le := mid.1.trans mid.2
  have shape := repr.trans (List.append_assoc ..)
  obtain ⟨a,b,ap,bq,f,_,idx,_⟩ := found.thread.cut arr shape valid left l
    (fun p hit => (List.mem_append.mp hit).elim (fun z => (m p z).1) (fun z => le.trans_lt (r p z)))
  have start := found.previous
  rw [prev,ap] at start
  have eq : edges.i=loc a := Word.ptr.inj (edges.left.symm.trans start)
  rw [←eq] at f
  have right := Option.some.inj (edges.next.symm.trans f)
  exact ⟨_,_,shape,idx.symm.trans edges.lower,by rw [ap,eq];rfl,by rw [wingEnd,List.head?_map,bq,right];rfl⟩

theorem Thread.grows {h k L loc} (th : Thread h L loc) (g : Grows h k) : Thread k L loc :=
  ⟨fun p m => g.sample (th.rows p m),th.unique,⟨g.links th.paths.forward,g.links th.paths.backward⟩⟩

theorem split_rank {L : List Point} {x : ℝ} (arr : ColumnArray L)
    (hit : arr.Valid x) {P Q : List Point} (shape : L=P++Q) (rank : P.length=arr.keys.first) :
    ∀p∈P,p.1≤x := by
  intro p m
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
  have bound : i<L.length := by rw [shape,List.length_append];omega
  have pos : L[i]=P[i] := by simp [shape,List.getElem_append_left hi]
  exact pos ▸ hit.1 i bound (hi.trans_eq rank)

theorem charge_split {L : List Point} (arr : ColumnArray L) (x : ℝ) {P Q : List Point}
    (start : P.length=arr.keys.first) (stop : arr.index x=(P++Q).length) :
    Q.length+(arr.right x).keys.size=arr.keys.size := by
  have order := arr.keys.ordered
  have ceiling := (arr.index_bounds x).2
  rw [List.length_append] at stop
  simp only [ColumnArray.right,SplitArraySpec.split,SplitArraySpec.slice,SplitArraySpec.size]
  unfold ColumnArray.index at stop ceiling
  omega

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
