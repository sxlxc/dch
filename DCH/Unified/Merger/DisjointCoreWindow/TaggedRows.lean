module
public import DCH.Unified.Merger.DisjointCoreWindow.IndexedOutput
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
open MergerReplace.Search (atAddr model node)

def Tagged (h : Heap) (vs : List Loc) (j : Links) :=
  PtrChainTagged h (atAddr (vs.map Loc.node)) (fun i => .ptr (atAddr (vs.map Loc.addr) i))
    ⟨model (vs.map Loc.point),j⟩

def before (l : List Loc) := optPtr (l.getLast?.map Loc.node)
def after (r : List Loc) := optPtr (r.head?.map Loc.node)
def pointsTo (xs : List Loc) (w : Word) := w = .nil ∨ ∃ v ∈ xs, w = .ptr v.node

def searchRow (v : Loc) (p q left right : Word) : Row :=
  ![.scalar v.point.pt.1,.scalar v.point.pt.2,.scalar v.point.tag.code,p,q,
    left,right,.ptr v.addr,.nil,.nil]

def Cell (h : Heap) (l : List Loc) (v : Loc) (r : List Loc) :=
  ∃ a b, pointsTo l a ∧ pointsTo r b ∧
    h.lookup v.node = some (searchRow v (before l) (after r) a b)

def Segment (h : Heap) (pre vs post : List Loc) :=
  ∀ l v r, vs = l ++ v::r → Cell h (pre ++ l) v (r ++ post)

variable {h : Heap} {vs l r : List Loc} {v : Loc} {j : Links}

theorem at_node {i : ℕ} (hi : i < vs.length) :
    atAddr (vs.map Loc.node) i = vs[i].node := by simp [atAddr,hi]

theorem before_eq (l : List Loc) (v : Loc) (r : List Loc) :
    (if l.length = 0 then Word.nil else .ptr (atAddr ((l ++ v::r).map Loc.node) (l.length-1))) =
      before l := by
  cases l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l w =>
    simp [before,atAddr,List.append_assoc,optPtr]

theorem after_eq (l : List Loc) (v : Loc) (r : List Loc) :
    (if l.length+1 = ((l ++ v::r).map Loc.point).length then Word.nil
      else .ptr (atAddr ((l ++ v::r).map Loc.node) (l.length+1))) = after r := by
  cases r with
  | nil => simp [after,optPtr]
  | cons w r => simp [after,optPtr,atAddr]

theorem row_eq (e : vs = l ++ v::r) (j : Links) :
    taggedRow (atAddr (vs.map Loc.node)) (fun i => .ptr (atAddr (vs.map Loc.addr) i))
      ⟨model (vs.map Loc.point),j⟩ l.length =
    searchRow v (before l) (after r) (linkWord (atAddr (vs.map Loc.node)) (j l.length false))
      (linkWord (atAddr (vs.map Loc.node)) (j l.length true)) := by
  have pt : node (vs.map Loc.point) l.length = v.point := by simp [node,e]
  have loc : atAddr (vs.map Loc.addr) l.length = v.addr := by simp [atAddr,e]
  subst vs
  simp only [taggedRow,ptrRow,model,pt,loc,before_eq]
  funext i;fin_cases i <;> first | rfl | exact after_eq l v r

theorem jump_ok (e : vs = l ++ v::r) (d : Bool) {q : Option ℕ}
    (direct : ∀ i, q = some i → i < vs.length ∧ (if d then l.length < i else i < l.length)) :
    pointsTo (if d then r else l) (linkWord (atAddr (vs.map Loc.node)) q) := by
  cases q with
  | none => exact .inl rfl
  | some i =>
    obtain ⟨hi,hdir⟩ := direct i rfl
    refine .inr ⟨vs[i],?_,by rw [linkWord,at_node hi]⟩
    subst vs
    cases d
    · rw [List.getElem_append_left (show i < l.length from hdir)]
      exact List.getElem_mem _
    have lt : l.length < i := hdir
    have sub (n : ℕ) (m : n < (v::r).length) (pos : 0 < n) : (v::r)[n] ∈ r := by
      cases n with
      | zero => contradiction
      | succ n => exact List.getElem_mem _
    rw [List.getElem_append_right (by omega)]
    exact sub _ _ (by omega)

theorem read (chain : Tagged h vs j) (e : vs = l ++ v::r) : Cell h l v r := by
  have hi : l.length < (model (vs.map Loc.point)).length := by simp [model,e]
  have rd := chain.nodeRow _ hi
  have key : atAddr (vs.map Loc.node) l.length = v.node := by simp [atAddr,e]
  rw [key,row_eq e] at rd
  have ok (d : Bool) := jump_ok e d (q:=j l.length d) (fun i er => by
    simpa only [model,List.length_map] using chain.directed l.length hi d i er)
  exact ⟨_,_,ok false,ok true,rd⟩

end TaggedLane

end DCH.Unified.Merger.DisjointCoreWindow
