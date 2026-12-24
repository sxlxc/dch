module
public import DCH.Unified.Merger.DisjointCoreFront.Edit
public import DCH.Unified.Merger.DisjointCoreFront.Domains
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

open TaggedBridgeSearch PointerBridgeSearch
open MergerReplace.Search (atAddr model)
open TieBookWrapper (Split sepKeys)
open DCH.JoinDelete.Physical (Directory)

structure Anchors where
  pivot : Loc
  loLoc : Word
  hiLoc : Word
  preHull : Word
  postHull : Word
  loSearch : Word
  hiSearch : Word

def Anchors.row (a : Anchors) :=
  locRow a.pivot a.loLoc a.hiLoc a.preHull a.postHull

def Anchors.rest (a : Anchors) (h : Heap) :=
  ((h.erase a.pivot.node).erase a.pivot.cache).erase a.pivot.addr

structure Located (x : Data) (b : Bool) (a : Anchors) : Prop where
  source : ∃ (i : ℕ) (hi : i < (x.lane b).length), (x.lane b)[i] = a.pivot ∧
    a.loLoc = prev ((x.lane b).map Loc.addr) i ∧ a.hiLoc = next ((x.lane b).map Loc.addr) i ∧
    a.loSearch = (if i = 0 then .nil else .ptr (addr x b (i-1))) ∧
    a.hiSearch = (if i+1 = (path x b).length then .nil else .ptr (addr x b (i+1)))
  hull : x.hullLinks a.pivot a.preHull a.postHull

structure Readable (h : Heap) (a : Anchors) : Prop where
  loc : h.lookup a.pivot.addr = some a.row
  cache : h.lookup a.pivot.cache = some (cacheRow a.pivot)
  node : ∃ q, h.lookup a.pivot.node = some q ∧ q 3 = a.loSearch ∧ q 4 = a.hiSearch ∧
    q 7 = .ptr a.pivot.addr
  distinct : a.pivot.cache ≠ a.pivot.node ∧ a.pivot.addr ≠ a.pivot.node ∧
    a.pivot.addr ≠ a.pivot.cache

variable {d : Directory} {x : Data} {b : Bool} {r : ℕ} {h : Heap}
  {I : Inputs} {H : Finset Point} {u : Point → ℕ} {p : Point}

theorem pivot_distinct (g : Graph x r h) {v : Loc} (m : v ∈ x.all) :
    v.cache ≠ v.node ∧ v.addr ≠ v.node ∧ v.addr ≠ v.cache := by
  have rest := (List.nodup_cons.mp g.unique).2
  have lane := (List.nodup_append.mp (List.nodup_append.mp rest).1).1
  obtain ⟨two,_,sep⟩ := List.nodup_append.mp lane
  have a : v.addr ∈ x.all.map Loc.addr := List.mem_map_of_mem m
  have c : v.cache ∈ x.all.map Loc.cache := List.mem_map_of_mem m
  have n : v.node ∈ x.all.map Loc.node := List.mem_map_of_mem m
  exact ⟨sep _ (List.mem_append_right _ c) _ n,sep _ (List.mem_append_left _ a) _ n,
    (List.nodup_append.mp two).2.2 _ a _ c⟩

theorem locate_pivot (g : Graph x r h) (l : Logical x I H u) (base : Bases d I x h)
    (vis : p ∈ I.visible) (win : Tie.leader I H p = b) :
    ∃ a, Located x b a ∧ Readable h a ∧ a.pivot.addr = u p ∧
      a.pivot.point = real H b p ∧ a.pivot.base = some (d.base p) ∧ a.pivot.side = b := by
  have name := l.names p vis
  rw [win] at name
  obtain ⟨v,m,point,eq⟩ := name
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
  let w := (x.lane b)[i]
  have lt : i < (path x b).length := by simpa [path,model] using hi
  have n : addr x b i = w.node := by simp [addr,atAddr,nodes,hi,w]
  have tag : tags x b i = .ptr w.addr := by simp [tags,atAddr,hi,w]
  have live : PtrChainTagged h (addr x b) (tags x b) ⟨path x b,x.jump b⟩ := (g.lanes b).tagged
  have rd := live.nodeRow i lt
  rw [n] at rd
  obtain ⟨side,empty,cache,pre,post,hull,loc⟩ := (g.lanes b).cells i hi
  have ne : w.base ≠ none := by
    change (x.lane b)[i].base ≠ none
    rw [Ne,empty,Loc.virtual,point,real]
    split_ifs <;> simp
  obtain ⟨j,hj⟩ := Option.ne_none_iff_exists'.mp ne
  have actual := (base.realBase _ (inAll m) j hj).2
  rw [point] at actual
  refine ⟨⟨w,_,_,pre,post,_,_⟩,⟨⟨i,hi,rfl,rfl,rfl,rfl,rfl⟩,hull⟩,
    ⟨loc,cache,⟨_,rd,rfl,rfl,tag⟩,pivot_distinct g (inAll m)⟩,
    eq,point,hj.trans (congrArg some actual),side⟩

end DCH.Unified.Merger.DisjointCoreFront
