module

public import DCH.Unified.Merger.PhysMergerImpl.Probe
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerImpl
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Phase
open SymbolicApply SplitterIO MergerCharges
open Splitter (physSplitter values firstPtr)
open FingerTree24Mut (Item)
open FingerTree24SplitJoin (Rep)
open Color (port)


variable {s : Color.State} {base frame h g : Rows 10} {side : Bool}
    {ps : List Point} {red blue : SymShortcut} {xs : List Item}
    {c : ProtectedColoring (values xs).length} {p fee : ℕ}

theorem packet_extend (a : Splitter.Packet frame xs h) (df : h.Disjoint g) :
    Splitter.Packet (frame ∪ g) xs (h ∪ g) := by
  induction a with
  | nil => exact .nil
  | @cons i xs h r _ fresh key pay next safe ih =>
    rw [← Finmap.insert_union]
    exact .cons (ih (fun _ m => df _ (Finmap.mem_insert.mpr (.inr m))))
      (fun m => (Finmap.mem_union.mp m).elim fresh (df _ (Finmap.mem_insert.mpr (.inl rfl))))
      key pay next safe

theorem line_extend {w : Word} (a : Probe.Line frame w red) : Probe.Line (frame ∪ g) w red := by
  obtain ⟨j,l,r,e,v,u,b,lk,f,k,pr,nx,⟨m,rd,o⟩,⟨n,read,z⟩⟩ := a
  have inc : Seed.Contains frame (frame ∪ g) := fun _ _ h =>
    (Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some h)).trans h
  exact ⟨j,l,r,e,v,u,b,inc _ _ lk,f,k,pr,nx,⟨m,inc _ _ rd,o⟩,⟨n,inc _ _ read,z⟩⟩

theorem Input.extend (a : Input s base frame side ps red blue xs c p fee)
    (df : s.heap.Disjoint g) :
    Input ⟨s.reg,s.heap ∪ g⟩ base (frame ∪ g) side ps red blue xs c p fee := by
  induction a with
  | paused mode tree heap sep shrink r b =>
    rw [heap,rows_disjoint_union_left] at df
    exact .paused mode tree (by change s.heap ∪ g = _; rw [heap,rows_union_assoc])
      (rows_disjoint_union_right.mpr ⟨sep,df.1⟩) shrink (line_extend r) (line_extend b)
  | @opened xs p h c mode one tree r b =>
    have eq : s.heap = h ∪ frame := tree.heap
    rw [eq,rows_disjoint_union_left] at df
    exact .opened mode one ⟨tree.shape,by change s.heap ∪ g = _; rw [eq,rows_union_assoc],
      rows_disjoint_union_right.mpr ⟨tree.disj,df.1⟩,tree.left,tree.right,tree.count,tree.null,tree.unit⟩
      (line_extend r) (line_extend b)
  | joined mode two left right nx ny packet ptr heap dis sep sorted r b lo hi =>
    rw [heap,rows_disjoint_union_left] at df
    exact .joined mode two left right nx ny (packet_extend packet df.2) ptr
      (by change s.heap ∪ g = _; rw [heap,rows_union_assoc _ _ g])
      dis (rows_disjoint_union_right.mpr ⟨sep,df.1⟩) sorted (line_extend r) (line_extend b) lo hi

/-- Extract the exact new footprint. Neither a closed handle nor the two
open results retain any scratch rows beyond these trees. -/
theorem isolate {es : Entries} {colors : ProtectedColoring es.length}
    (part : Probe.Partition es colors (s.base (R:=32) (K:=MarkRegs)) frame p) :
    ∃ h, s.heap = h ∪ frame ∧ h.Disjoint frame ∧
      ∀ f, h.Disjoint f → Probe.Partition es colors
        (Store.base (R:=32) (K:=MarkRegs) ⟨s.reg,h ∪ f⟩) f p := by
  rcases part with ⟨flag,none,h,heap,dis,tree⟩ | ⟨i,x,l,r,u,v,un,last,heap,lr,df,a,b,eq⟩
  · exact ⟨h,heap,dis,fun _ sep => .inl ⟨flag,none,h,rfl,sep,tree⟩⟩
  exact ⟨l ∪ r,heap,df,fun _ sep => .inr ⟨i,x,l,r,u,v,un,last,rfl,lr,sep,a,b,eq⟩⟩

end Phase

end DCH.Unified.Merger.PhysMergerImpl
