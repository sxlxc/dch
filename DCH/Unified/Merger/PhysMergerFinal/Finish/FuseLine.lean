module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseChunk
import Mathlib.Tactic

/-! The logical lane determines the scalar mask at every position. In
particular, a vertex next to an unmarked point is never compressed. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {base : Heap} {y : Loc} {xs ys : List Loc}

theorem triples (a : State x root h) (m : v ∈ x.lane d) (deep_ : Deep x v.addr) :
    ∃ pre p q tail, x.lane d = pre ++ p::v::q::tail ∧
      p.shortcut ≠ none ∧ v.shortcut ≠ none ∧ q.shortcut ≠ none := by
  obtain ⟨b,pre,p,w,q,tail,eq,e,hit⟩ := deep_
  have mw : w ∈ x.lane b := by simp [eq]
  obtain ⟨mem,side⟩ := a.mem_marked (vs:=[v]) mw (by simpa)
    (List.mem_map.mpr ⟨_,List.mem_cons_self,e.symm⟩)
  subst b
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨_,_,_,_,eq,hit.1,hit.2.1,hit.2.2.1⟩

theorem unique_slot (a : State x root h) (lane : x.lane d = pre ++ v::tail)
    (other : x.lane d = xs ++ v::ys) : pre = xs ∧ tail = ys := by
  have nd := (a.lanes d).unique.of_map
  exact FingerTree24Mut.nodup_append_mid_inj
    (pre1:=pre) (suf1:=tail) (pre2:=xs) (suf2:=ys) (x:=v)
    (by simpa [lane] using nd) (by simpa using lane.symm.trans other)

theorem next_free (a : State x root h) (lane : x.lane d = pre ++ l::v::tail)
    (west : l.shortcut = none) : ¬Deep x v.addr := by
  intro m
  obtain ⟨xs,p,q,ys,other,hit,_⟩ := triples (d:=d) a (by simp [lane]) m
  have eq := (unique_slot (d:=d) (v:=v) (pre:=pre++[l]) (tail:=tail)
    (xs:=xs++[p]) (ys:=q::ys) a (by simp [lane]) (by simp [other])).1
  have same : l = p := Option.some.inj (by simpa using congrArg List.getLast? eq)
  exact hit (same ▸ west)

theorem prev_free (a : State x root h) (lane : x.lane d = pre ++ v::r::tail)
    (east : r.shortcut = none) : ¬Deep x v.addr := by
  intro m
  obtain ⟨xs,p,q,ys,other,_,_,hit⟩ := triples (d:=d) a (by simp [lane]) m
  have eq := (unique_slot (xs:=xs++[p]) (ys:=q::ys) a lane (by simp [other])).2
  exact hit ((List.cons.inj eq).1 ▸ east)

theorem line (a : State x root h) (lane : x.lane d = pre ++ v::tail) :
    ∃ row, h.lookup v.addr = some row ∧ row 2 = .ptr v.cache ∧
      row 1 = front (tail.map Loc.addr) ∧ row 3 = optPtr (pre.map Loc.addr).getLast? ∧
      row 7 = optPtr v.shortcut := by
  have lt : pre.length < (x.lane d).length := by simp [lane]
  have at_ : (x.lane d)[pre.length] = v := by simp [lane]
  obtain ⟨_,_,⟨_,lk,_,n,p,q,_,_,mark⟩,_⟩ := (a.lanes d).cells _ lt
  rw [at_] at lk p mark
  refine ⟨_,lk,p,?_,?_,mark⟩
  · rw [n,lane,List.map_append,DisjointCore.next,front,List.getElem?_append_right (by simp)]
    simp [List.head?_eq_getElem?]
  rw [q,lane,List.map_append,DisjointCore.prev]
  simp

theorem cache (a : State x root h) (m : v ∈ x.lane d) :
    (∃ row, h.lookup v.cache = some row ∧ row 6 = .ptr v.addr) ∧
      TaggedPointRow h v.cache v.point := by
  obtain ⟨_,lt,rfl⟩ := List.mem_iff_getElem.mp m
  obtain ⟨_,rd,k,link⟩ := ((a.lanes d).cells _ lt).2.2.2
  exact ⟨⟨_,rd,link⟩,_,rd,k 0 (by decide),k 1 (by decide),k 2 (by decide)⟩

theorem off_addr (a : State x root h) (m : v ∈ x.lane d) :
    v.addr ∉ root :: (x.cuts b).flatMap Cut.ids ∧
    v.cache ∉ root :: (x.cuts b).flatMap Cut.ids ∧ v.cache ∉ x.all.map Loc.addr := by
  have sep := (List.nodup_append.mp (List.nodup_append.mp (List.nodup_cons.mp a.unique).2).1)
  have off := first_clear a.unique d b v m
  have tags := List.mem_map_of_mem (f:=Loc.addr) (mem_all m)
  have data := List.mem_map_of_mem (f:=Loc.cache) (mem_all m)
  have cuts {i} (mi : i ∈ (x.cuts b).flatMap Cut.ids) : i ∈ (pool x).flatMap Cut.ids := by
    obtain ⟨_,mu,hit⟩ := List.mem_flatMap.mp mi
    exact List.mem_flatMap.mpr ⟨_,mem_pool mu,hit⟩
  refine ⟨?_,?_,?_⟩
  · intro hit
    exact sep.2.2 _ (List.mem_append_left _ (List.mem_append_left _ tags)) _
      (cuts ((List.mem_cons.mp hit).resolve_left off.1.symm)) rfl
  · intro hit
    exact sep.2.2 _ (List.mem_append_left _ (List.mem_append_right _ data)) _
      (cuts ((List.mem_cons.mp hit).resolve_left off.2.2.symm)) rfl
  intro hit
  exact (List.nodup_append.mp (List.nodup_append.mp sep.1).1).2.2 _ hit _ data rfl

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
