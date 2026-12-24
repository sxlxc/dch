module

public import DCH.Hull.ChartBucketEnrolArchive
import Mathlib.Tactic

/-! Both query directions start from a real leaf row. Only the page
itself overlaps the mutable area. The navigation key's child field is
null, and the page has its new registry backlink. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.LeafPage
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys (Key)
open Sentinels.Symbolic (Leaf)
open Sentinels.Symbolic.RecordKeys.HierarchySeekMachine (Held)
open BucketMemory.Native.Historical (Preserves SideAt)
open Enrol (Book Added expand extend Vacant)
open scoped Classical

variable {c : Config} {m : Fleet} {q h k : Rows 6} {epoch : Epoch} {u r a i l : ℕ}
variable {v : Row} {d : Book} {fb : Record} {x : Leaf}

def tree (initial : Sentinels.Symbolic.State) (x : Leaf) : Sentinels.Symbolic.State :=
  let t : Sentinels.Symbolic.Tree 0 := (initial.fresh,x)
  ⟨.live 0 t,initial.fresh+1,Function.update initial.extents initial.fresh (Sentinels.Symbolic.self 0 t)⟩

def leaf (epoch : Epoch) (x : Leaf) := {epoch with tree := tree epoch.tree x}

theorem leaf_eq (c : Config) (x : Leaf) (empty : epoch.tree.root=.empty) :
    Split.inserted c epoch x=leaf epoch x := by
  simp only [Split.inserted,Sentinels.Symbolic.insertKey,Sentinels.Symbolic.put,empty];rfl

theorem nodes (epoch : Epoch) (x : Leaf) :
    (leaf epoch x).tree.root.nodes=[epoch.tree.fresh] := rfl

theorem linked (add : Added c u r h k epoch.db d v) (old : Archive c h m epoch q fb)
    (slot : Vacant c m h r a) (off : r∉q.keys) (private_ : a∉q.keys) :
    let post := expand c d u r (.ptr r)
    let row := Function.update v 4 (Word.ptr (d.nodes.address (.head u)))
    let p := q.insert r row
    Preserves q p ∧ Preserves p k ∧ ∀j∈p.keys,j∈post.pages ∨ j∉post.area (extend m r a) := by
  have keep (j) (hj : j∈q.keys) := add.same _ (Payload.kept old.reads hj) (fun eq => off (eq ▸ hj))
  refine ⟨?_,?_,?_⟩
  · intro j z rd
    exact (Finmap.lookup_insert_of_ne _ (fun (eq : j=r) => off (eq ▸ Finmap.mem_of_lookup_eq_some rd))).trans rd
  · intro j z rd
    by_cases diff : j=r
    · subst j;rw [Finmap.lookup_insert] at rd;exact add.back.trans rd
    rw [Finmap.lookup_insert_of_ne _ diff] at rd
    exact (keep j (Finmap.mem_of_lookup_eq_some rd)).trans (old.reads _ _ rd)
  · intro j hj
    rw [Registry.Native.addKey] at hj
    rcases Finset.mem_insert.mp hj with eq|mem
    · subst j;exact Or.inl (Finset.mem_insert_self ..)
    · exact Or.inr (add.free slot _ (Payload.kept old.reads mem)
        (fun eq => off (eq ▸ mem)) (fun eq => private_ (eq ▸ mem)) (Finset.disjoint_left.mp old.apart mem))

theorem route (add : Added c epoch.tree.fresh r h k epoch.db d v)
    (old : Archive c h m epoch q fb) (slot : Vacant c m h r a)
    (off : r∉q.keys) (private_ : a∉q.keys) (x : Leaf)
    (key : SideAt fb c.tag q l (.key (Key.named c.tag x)))
    (nil_ : Held (Arena.project q) l 3 .nil) (leaf_ : v 0=.nil) :
    let post := expand c d epoch.tree.fresh r (.ptr r)
    Routing post k (extend m r a) (leaf epoch x) ∧
    Stream.Stable post k (extend m r a) (leaf epoch x) fb .nil := by
  let u := epoch.tree.fresh
  let post := expand c d u r (.ptr r)
  let row := Function.update v 4 (Word.ptr (d.nodes.address (.head u)))
  let p := q.insert r row
  obtain ⟨keep,live,free⟩ := linked add old slot off private_
  have ptr : post.page u=r := Function.update_self ..
  have rd : p.lookup r=some row := Finmap.lookup_insert _
  have path : Directory post.page (Arena.project p) post.root
      (Sentinels.Symbolic.RecordKeys.Root.named post.tag (leaf epoch x).tree.root) := by
    refine ⟨congrArg Word.ptr ptr.symm,?_⟩
    change ∃z,(Arena.project p).lookup (post.page u)=some z ∧ z 0=.nil
    rw [ptr];exact ⟨_,data rd,leaf_⟩
  refine ⟨⟨⟨Arena.project p,path,?_,?_⟩,?_⟩,⟨p,⟨?_,?_⟩,live,free⟩⟩
  · intro j w hit
    rw [Arena.project_lookup] at hit
    obtain ⟨b,seen,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact data (live _ _ seen)
  · rw [Arena.project_keys];exact free
  · intro j hj
    rw [nodes] at hj
    obtain rfl := List.mem_singleton.mp hj
    exact (add.head_iff _).mpr (Or.inl rfl)
  · have seen := key.mono keep
    have nil' : Held (Arena.project p) l 3 .nil := by
      apply nil_.mono
      intro j w hit
      rw [Arena.project_lookup] at hit
      obtain ⟨b,look,rfl⟩ := Option.map_eq_some_iff.mp hit
      exact data (keep _ _ look)
    exact ⟨fun _ _ => l,.leaf nil' seen.1 seen.2⟩
  · intro j hj
    rw [nodes] at hj
    obtain rfl := List.mem_singleton.mp hj
    change ∃z,p.lookup (post.page u)=some z ∧ z 4=.ptr (d.nodes.address (.head u))
    rw [ptr];exact ⟨row,rd,Function.update_self ..⟩

end DCH.Primal.Physical.ChartIndex.Buckets.LeafPage
