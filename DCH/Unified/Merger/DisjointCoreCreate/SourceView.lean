module
public import DCH.Unified.Merger.DisjointCoreCreate.SourceRows
public import DCH.Unified.Merger.DisjointCoreCreate.Inventory
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open DCH.JoinDelete.Physical (Directory)
open SymbolicCreate (HeapSub)
open TaggedBridgeSearch
open MergerReplace.Search (atAddr model)
open TieBookWrapper (Split rightRead)
variable {d : Directory} {I : Inputs} {b : Bool} {h k f : Heap} {xs : List Loc} {l n : Word}

structure SourceView (d : Directory) (I : Inputs) (b : Bool) (f h : Heap)
    (l n : Word) (xs : List Loc) (built : Heap) : Prop where
  live : ∀ i ∈ ids xs, i ∈ built
  points : xs.map Loc.point = source I ∅ b
  unique : (ids xs).Nodup
  new : ∀ i ∈ ids xs, i ∉ f
  head : l = first xs
  index : n = front (xs.map Loc.node)
  rows : RowsAt d b true h .nil xs
  search : PtrChainTagged h (atAddr (xs.map Loc.node)) (fun i => .ptr (atAddr (ids xs) i))
    ⟨model (xs.map Loc.point),fun _ _ => none⟩
  storage : ∃ z g, Split built g (z ∪ f) ∧ z.Disjoint f ∧ Inventory z (inv xs) ∧
    Inventory g (xs.map Loc.node) ∧ locators.owns l z ∧ DisjointCore.search.owns n g

theorem rows_mono {w : Word} (a : RowsAt d b true h w xs) (inc : HeapSub h k) :
    RowsAt d b true k w xs := by
  induction xs generalizing w with
  | nil => trivial
  | cons v vs ih =>
    obtain ⟨side,base,ci,cs,lk,rd,tail⟩ := a
    exact ⟨side,base,ci,cs,inc _ _ lk,inc _ _ rd,ih tail⟩

theorem view (a : Indexed d I b f h l n) (inc : HeapSub h k) :
    ∃ xs, SourceView d I b f k l n xs h := by
  obtain ⟨xs,ads,p,z,g,pts,nd,uniq,len,head,idx,part,sep,_,keys,back,ed,owns,tag,tree⟩ := a.parts
  obtain ⟨ys,rows,eq,points,nodes,caches⟩ := installed back ed
  have sub : HeapSub (z ∪ f) k := by
    intro i r lk
    apply inc
    rw [part.eq]
    exact rightRead part.sep lk
  refine ⟨ys,?_,points.trans pts,eq.symm ▸ nd,?_,head.trans (congrArg front eq.symm),
    by rw [nodes,idx],rows_mono rows sub,?_,?_⟩
  · intro i m
    rw [eq] at m
    have live := back.names.2 i (by simpa [ids] using m)
    rw [part.eq]
    exact Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_keys.mp (keys ▸ Finmap.mem_keys.mpr live)))))
  · intro i m
    rw [eq] at m
    have live := back.names.2 i (by simpa [ids] using m)
    exact sep _ (Finmap.mem_keys.mp (keys ▸ Finmap.mem_keys.mpr live))
  · rw [nodes,eq,points,pts]
    exact ⟨tree.toLayout,fun i hi => inc _ _ (tree.nodeRow i hi)⟩
  refine ⟨z,g,part,sep,?_,?_,owns,tag⟩
  · rw [inv,eq,caches]
    exact (back_rev back).same keys.symm
  rw [nodes]
  rw [idx] at tag
  exact search_inv tag (fun _ _ => part.read) tree
    (by rw [← pts,List.length_map,len]) uniq

theorem SourceView.stream (a : SourceView d I b f h l n xs k) : Stream h xs :=
  stream_of_rows a.rows (fun _ _ => id)

theorem SourceView.length (a : SourceView d I b f h l n xs k) :
    xs.length = (I.side b).length + 4 := by
  rw [← source_length,← a.points,List.length_map]

structure Pair (d : Directory) (I : Inputs) (f : Heap) (s : Store R_core 10)
    (xs ys : List Loc) : Prop where
  lanes : ∃ m, SourceView d I false f s.heap ((wide s).reg 17) ((wide s).reg 18) xs m ∧
    SourceView d I true m s.heap ((wide s).reg 0) ((wide s).reg 10) ys s.heap
  unique : (ids (xs++ys)).Nodup
  fresh : ∀ i ∈ ids (xs++ys), i ∉ f

theorem pair {s : Store R_core 10} (src : Sources d I f s) : ∃ xs ys, Pair d I f s xs ys := by
  obtain ⟨m,a,b⟩ := src.parts
  obtain ⟨xs,l⟩ := view a b.keep
  obtain ⟨ys,r⟩ := view b (fun _ _ => id)
  refine ⟨xs,ys,⟨m,l,r⟩,?_,?_⟩
  · rw [ids,List.map_append,List.nodup_append]
    exact ⟨l.unique,r.unique,fun i mi j mj eq => r.new j mj (eq ▸ l.live _ mi)⟩
  intro i mi
  rw [ids,List.map_append,List.mem_append] at mi
  rcases mi with x|y
  · exact l.new i x
  intro mf
  obtain ⟨_,lk⟩ := Finmap.mem_iff.mp mf
  exact r.new i y (Finmap.mem_of_lookup_eq_some (a.keep _ _ lk))

end DCH.Unified.Merger.DisjointCoreCreate
