module
public import DCH.Unified.Merger.DisjointCore.BookedRows
public import DCH.Unified.Merger.DisjointCore.Representation
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine HeapFrame DCH.Merger
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap volume)
open SplitterFast (fastSplitter)
open scoped Classical

variable {r : ℕ} {I : Inputs} {H : Finset Point} {u : Point → ℕ} {h g : Heap} {x : Data}

private theorem count_rows (n a b c k : ℕ) (src : a ≤ 8*n) (cut : b ≤ a)
    (budget : c ≤ (6+k)*(256*n)) (pos : 0 < n) :
    a+a+a+3*b+c+1+8*n ≤ (57+(6+k)*256)*n := by
  rw [Nat.add_mul,Nat.mul_assoc]
  omega

theorem Graph.incident_space (graph : Graph x r h) (l : Logical x I H u) :
    h.keys.card + 8*volume I + volume I ≤ C_core*volume I := by
  have localSize (b) (s) (m : s ∈ x.archive b) : s.ids.length ≤
      (6+fastSplitter.C)*(1+s.inner.length) := by
    obtain ⟨_,len,rep,_⟩ := (graph.resident b).trees s m
    exact siteSize len rep
  have budget := (archiveSize (ss:=x.both) (fun s m =>
    (List.mem_append.mp m).elim (localSize false s) (localSize true s))).trans
    (Nat.mul_le_mul_left _ l.capacity)
  have cut : (x.cuts false ++ x.cuts true).length ≤ x.all.length := by
    rw [Data.all,List.length_append,List.length_append]
    exact Nat.add_le_add (l.cuts false) (l.cuts true)
  apply le_trans _ (Nat.mul_le_mul_right (volume I) bound.property.2.2.1)
  rw [Nat.add_mul,Nat.one_mul]
  apply Nat.add_le_add_right
  rw [graph.cover,List.toFinset_card_of_nodup graph.unique]
  simp only [Data.ids,Cut.count,List.length_cons,List.length_append,List.length_map] at cut ⊢
  exact count_rows _ _ _ _ fastSplitter.C l.size cut budget (by unfold volume; omega)

theorem DraftRep.incident_room {d : Directory} {k : ℕ} (rep : DraftRep d r I H u k h) :
    h.keys.card + 8*volume I + volume I ≤ C_core*volume I := by
  obtain ⟨_,graph,logical,_⟩ := rep.layout
  exact graph.incident_space logical

theorem IncidentLane.Book.size {p : Word} {xs : List (Loc × IncidentRec)}
    (book : Book h g p xs) : g.keys.card = h.keys.card + xs.length := by
  rw [book.domain,Finset.card_union_of_disjoint, List.toFinset_card_of_nodup book.distinct.1,
    List.length_map]
  apply Finset.disjoint_left.mpr
  intro i live entry
  obtain ⟨z,m,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp entry)
  exact book.distinct.2 _ m (Finmap.mem_keys.mp live)

end DCH.Unified.Merger.DisjointCore
