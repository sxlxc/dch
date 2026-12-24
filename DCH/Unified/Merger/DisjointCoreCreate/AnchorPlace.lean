module
public import DCH.Unified.Merger.DisjointCoreCreate.EventOrigins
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

open MergerInit SymbolicCreate Bridge Archive
namespace Anchors

def Interior (xs : List Loc) (z : SymX) :=
  ∃ p v q, Consecutive xs p v ∧ Consecutive xs v q ∧ z = .point v.point

def Located (xs ys : List Loc) (z : SymX) := Cross xs ys z ∨ Interior xs z

def lt (t : Params) (g : SymGap) := g.lo.evalX t < g.hi.evalX t
def ordered (t : Params) (g h : SymGap) := g.hi.evalX t ≤ h.lo.evalX t

structure Placed (xs ys : List Loc) (t : Params) (gs : List SymGap) : Prop where
  width : ∀ g ∈ gs, lt t g
  order : gs.Pairwise (ordered t)
  ends : ∀ g ∈ gs, Located xs ys g.lo ∧ Located xs ys g.hi

variable {xs ys : List Loc} {t : Params} {I J : Inputs} {x : Data} {d : Bool}

theorem inside {v : Loc} (m : v ∈ xs) (ord : xs.Pairwise (fun p q => (p.eval t).1 < (q.eval t).1))
    (lo : ∃ p ∈ xs, (p.eval t).1 < (v.eval t).1)
    (hi : ∃ p ∈ xs, (v.eval t).1 < (p.eval t).1) : Interior xs (.point v.point) := by
  obtain ⟨as,bs,rfl⟩ := List.append_of_mem m
  obtain ⟨_,r,c⟩ := List.pairwise_append.mp ord
  obtain ⟨u,l,a⟩ := lo
  obtain ⟨w,h,b⟩ := hi
  have left : as ≠ [] := by
    intro e;rw [e,List.nil_append,List.mem_cons] at l
    exact l.elim (fun eq => a.ne (by rw [eq])) fun n => a.asymm ((List.pairwise_cons.mp r).1 _ n)
  have right : bs ≠ [] := by
    rintro rfl
    rcases List.mem_append.mp h with n|n
    · exact b.asymm (c _ n _ List.mem_cons_self)
    simp at n;exact b.ne (by rw [n])
  have decomp : ∃ us p, as = us ++ [p] := ⟨_,_,(List.dropLast_append_getLast left).symm⟩
  obtain ⟨us,p,rfl⟩ := decomp
  obtain ⟨q,qs,rfl⟩ := List.exists_cons_of_ne_nil right
  exact ⟨p,v,q,⟨us,q::qs,by simp⟩,⟨_,qs,rfl⟩,rfl⟩

theorem surrounded {lo hi z : SymX} (p : Projection x I J t)
    (a : Cross (x.lane d) (x.lane (!d)) lo) (b : Cross (x.lane d) (x.lane (!d)) hi)
    (m : Source (x.lane d) z) (l : lo.evalX t < z.evalX t) (r : z.evalX t < hi.evalX t) :
    Interior (x.lane d) z := by
  obtain ⟨v,m,rfl⟩ := m
  obtain ⟨_,_,_,_,a,u,rfl,test⟩ := a
  obtain ⟨_,_,_,_,b,w,rfl,check⟩ := b
  have ord := upperChain_increasing (J.side d).toFinset
  rw [← p.chain d,List.pairwise_map] at ord
  exact inside m ord ⟨_,a.mem.1,(geometry p a u test).first.1.trans l⟩
    ⟨_,b.mem.2,r.trans (geometry p b w check).first.2⟩

end Anchors
end DCH.Unified.Merger.DisjointCoreCreate
