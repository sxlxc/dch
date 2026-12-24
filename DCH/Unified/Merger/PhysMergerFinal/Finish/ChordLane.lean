module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ChordBirth
public import DCH.Unified.Merger.SpineFront.PostFront
import Mathlib.Tactic

/-! Reading the path for a new cut directly from a stored lane. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Chord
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

open SpineFront (FullLanes)
variable {pre tail xs : List Loc}

theorem at_slot (a : FullLanes h d xs) (e : xs = pre ++ v::tail) :
    (∃ row, h.lookup v.addr = some row ∧ row 2 = .ptr v.cache ∧
      row 1 = front (tail.map Loc.addr)) ∧ TaggedPointRow h v.cache v.point := by
  have lt : pre.length < xs.length := by simp [e]
  have at_ : xs[pre.length] = v := by simp [e]
  obtain ⟨_,_,⟨_,lk,_,n,p,_⟩,_,rd,q,_⟩ := a.cells _ lt
  rw [at_] at lk p rd q
  refine ⟨⟨_,lk,p,?_⟩,_,rd,q 0 (by decide),q 1 (by decide),q 2 (by decide)⟩
  rw [n,e,List.map_append,DisjointCore.next,front,List.getElem?_append_right (by simp)]
  simp [List.head?_eq_getElem?]

theorem along (a : FullLanes h d xs) (e : xs = pre ++ vs ++ r::tail) :
    Path h r vs := by
  induction vs generalizing pre with
  | nil => trivial
  | cons v vs ih =>
    have cut : xs = pre ++ v :: (vs ++ r::tail) := by simp [e]
    obtain ⟨⟨_,lk,_,n⟩,_⟩ := at_slot a cut
    refine ⟨⟨_,lk,n.trans ?_⟩,?_,ih (pre:=pre++[v]) (by simp [e])⟩
    · cases vs <;> rfl
    have nd := a.unique
    rw [cut,List.map_append,List.map_cons] at nd
    exact fun eq => (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1 (by simp [eq])

theorem Window.of_lane (a : FullLanes h d (span pre l vs r tail)) (inside : vs ≠ [])
    (hdr : ∃ row, h.lookup root = some row ∧ row (cutHeadField d) = optPtr top)
    (live : Live h top) : Window h root d l r vs top := by
  obtain ⟨⟨_,lk,p,n⟩,lp⟩ := at_slot (pre:=pre) (v:=l) (tail:=vs ++ r::tail) a (by simp [span])
  obtain ⟨⟨_,rd,q,_⟩,rp⟩ := at_slot (pre:=(pre++[l])++vs) (v:=r) (tail:=tail) a rfl
  exact ⟨hdr,live,⟨_,lk,p,n.trans (by cases vs <;> rfl)⟩,⟨_,rd,q⟩,lp,rp,
    along (pre:=pre++[l]) (tail:=tail) a rfl,inside⟩

theorem Output.old {row : Row} (x : Output h g root d l r vs top c)
    (rd : h.lookup i = some row) :
    ∃ q, g.lookup i = some q ∧ ∀ j, q j =
      if (top = some i ∧ j = 7) ∨ (root = i ∧ j = cutHeadField d) ∨
          (i ∈ vs.map Loc.addr ∧ j = 7) then .ptr c.addr else row j := by
  obtain ⟨_,p,_⟩ := x.split
  have lab := label_lookup (h:=h) (j:=i) (i:=c.addr) (vs:=vs)
  rw [rd,Option.map_some] at lab
  obtain ⟨_,lk,b⟩ := SpineFront.read_update lab (some root) (cutHeadField d) (.ptr c.addr)
  obtain ⟨_,ls,z⟩ := SpineFront.read_update lk top 7 (.ptr c.addr)
  rw [p.eq]
  refine ⟨_,TieBookWrapper.leftRead ls,fun j => ?_⟩
  rw [z,b]
  by_cases t : top = some i ∧ j = 7
  · simp [t]
  by_cases u : root = i ∧ j = cutHeadField d
  · simp [u]
  by_cases m : i ∈ vs.map Loc.addr <;> simp [m,t,u,Function.update_apply]

theorem Output.keep {row : Row} (x : Output h g root d l r vs top c)
    (rd : h.lookup i = some row) (nr : root ≠ i) (nt : top ≠ some i)
    (nv : i ∉ vs.map Loc.addr) : g.lookup i = some row := by
  obtain ⟨_,lk,q⟩ := x.old rd
  exact lk.trans (congrArg some (funext fun j => by simp [q,nr,nt,nv]))

end DCH.Unified.Merger.PhysMergerFinal.Finish.Chord
