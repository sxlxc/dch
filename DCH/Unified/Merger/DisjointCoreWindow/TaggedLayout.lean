module
public import DCH.Unified.Merger.DisjointCoreWindow.TaggedRows
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

namespace TaggedLane
open PointerBridgeSearch TaggedBridgeSearch
open MergerReplace.Search (atAddr model)

variable {h : Heap} {vs l r : List Loc} {v : Loc} {w : Word}

theorem encode_jump (e : vs = l ++ v::r) (d : Bool) (ok : pointsTo (if d then r else l) w) :
    ∃ q : Option ℕ, linkWord (atAddr (vs.map Loc.node)) q = w ∧
      ∀ i, q = some i → i < vs.length ∧ (if d then l.length < i else i < l.length) := by
  rcases ok with rfl|⟨z,m,rfl⟩
  · exact ⟨none,rfl,by simp⟩
  subst vs
  cases d
  · obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp (show z ∈ l from m)
    refine ⟨some i,?_,by simp;omega⟩
    have len : i < (l ++ v :: r).length := by simp;omega
    rw [linkWord,at_node len,List.getElem_append_left hi]
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp (show z ∈ r from m)
  refine ⟨some (l.length + (i+1)),?_,by simp;omega⟩
  simp [linkWord,atAddr,hi]

def NodeAt (h : Heap) (vs : List Loc) (i : ℕ) (links : Bool → Option ℕ) :=
  h.lookup (atAddr (vs.map Loc.node) i) =
    some (taggedRow (atAddr (vs.map Loc.node)) (fun n => .ptr (atAddr (vs.map Loc.addr) n))
      ⟨model (vs.map Loc.point),fun _ => links⟩ i) ∧
  ∀ d k, links d = some k → k < vs.length ∧ (if d then i < k else k < i)

theorem encode_cell (e : vs = l ++ v::r) (cell : Cell h l v r) :
    ∃ links, NodeAt h vs l.length links := by
  obtain ⟨a,b,la,rb,rd⟩ := cell
  obtain ⟨i,le,left⟩ := encode_jump e false la
  obtain ⟨j,re,right⟩ := encode_jump e true rb
  refine ⟨fun d => if d then j else i,?_,fun d => by cases d;exact left;exact right⟩
  have key : atAddr (vs.map Loc.node) l.length = v.node := by simp [atAddr,e]
  rw [key,row_eq e]
  rw [← le,← re] at rd
  exact rd

theorem assemble (nd : (vs.map Loc.node).Nodup)
    (path : ∀ l v r, vs = l ++ v :: r → Cell h l v r) : ∃ j, Tagged h vs j := by
  have rows (i : ℕ) (hi : i < vs.length) : ∃ links, NodeAt h vs i links := by
    have eq : vs = vs.take i ++ vs[i] :: vs.drop (i+1) := by
      rw [← List.drop_eq_getElem_cons hi,List.take_append_drop]
    have out := encode_cell eq (path _ _ _ eq)
    rwa [List.length_take,min_eq_left hi.le] at out
  let jump : Links := fun i => if hi : i < vs.length then (rows i hi).choose else fun _ => none
  have ok (i) (hi : i < vs.length) : NodeAt h vs i (jump i) := by
    rw [show jump i = _ from dite_eq_left hi]
    exact (rows i hi).choose_spec
  have len : (model (vs.map Loc.point)).length = vs.length := List.length_map _
  refine ⟨jump,⟨⟨?_,fun _ _ => rfl,fun _ _ => rfl,?_⟩,?_⟩⟩
  · intro i hi j hj eq
    have a : i < (vs.map Loc.node).length := by rw [List.length_map,← len];exact hi
    have b : j < (vs.map Loc.node).length := by rw [List.length_map,← len];exact hj
    have e : (vs.map Loc.node)[i] = (vs.map Loc.node)[j] := by
      simpa only [atAddr,List.getElem?_eq_getElem a,List.getElem?_eq_getElem b,Option.getD_some] using eq
    exact nd.getElem_inj_iff.mp e
  · intro i hi d j hit
    change i < (model (vs.map Loc.point)).length at hi
    simp only [len] at hi
    simp only [len]
    exact (ok i hi).2 d j hit
  intro i hi
  exact (ok i (len ▸ (show i < (model (vs.map Loc.point)).length from hi))).1

end TaggedLane

end DCH.Unified.Merger.DisjointCoreWindow
