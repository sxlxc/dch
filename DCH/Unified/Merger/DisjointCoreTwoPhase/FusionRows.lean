module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Output
public import DCH.Unified.Merger.DisjointCoreTwoPhase.WindowInput
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

variable {side : Bool}

namespace Fusion

def EndRows (f : Heap) (d : BoundRec) :=
  f.lookup d.addr = some (boundRow d) ∧ ∀ l ∈ d.line, f.lookup l.addr = some (lineRow l)

def Job.endpoints (j : Job) (f : Heap) :=
  EndRows f j.lo ∧ EndRows f j.hi ∧ EndRows f j.revLo ∧ EndRows f j.revHi

structure ReverseTree (side : Bool) (f : Heap) (y : SiteData) : Prop where
  keys : y.keys = Candidate.keys y.inner
  plain : y.owner = none
  flags : y.flags = .scalar (Candidate.closedCode (!side)) ∧ {y with closed := false}.flags = .scalar (Candidate.openCode (!side))
  closed : y.closed
  tree : fastSplitter.closed y.handle y.entries (SplitterIO.allBoth _) y.splitterPhi y.storage
  sub : Seed.Contains y.storage f
  bare : y.addr ∉ y.storage

variable {f g : Heap} {j : Job} {x y : SiteData} {a b : Word}

theorem EndRows.mono {d : BoundRec} (rows : EndRows f d) (sub : Seed.Contains f g) :
    EndRows g d := ⟨sub _ _ rows.1,fun l m => sub _ _ (rows.2 l m)⟩

theorem Job.endpoints_mono (rows : j.endpoints f) (sub : Seed.Contains f g) :
    j.endpoints g := ⟨rows.1.mono sub,rows.2.1.mono sub,rows.2.2.1.mono sub,rows.2.2.2.mono sub⟩

theorem Worklist_mono {xs : List SiteData} (rows : Worklist f xs) (sub : Seed.Contains f g) :
    Worklist g xs := by
  induction xs with
  | nil => trivial
  | cons z xs ih =>
    obtain ⟨⟨p,q,l,r,u,v,hd,lo,hi⟩,tail⟩ := rows
    exact ⟨⟨p,q,l,r,u,v,sub _ _ hd,sub _ _ lo,sub _ _ hi⟩,ih tail⟩

theorem ReverseTree.mono (tree : ReverseTree side f y) (sub : Seed.Contains f g) :
    ReverseTree side g y :=
  {tree with sub := fun _ _ lk => sub _ _ (tree.sub _ _ lk)}

theorem Result.reverse (res : Result side j x y f) : ReverseTree side (layer f j x y a b) y := by
  have inc : Seed.Contains y.storage (layer f j x y a b) := fun _ _ lk =>
    Divide.include_insert (res.new _) _ _ _
      (Divide.include_insert res.fresh _ _ _ (TieBookWrapper.leftRead lk))
  refine ⟨?_,congrArg SiteData.owner res.shape,?_,res.candidate.2.2.2.1,res.tree,inc,
    fun m => res.fresh (Finmap.mem_union.mpr (.inl m))⟩
  · rw [res.candidate.2.2.1]
    exact congrArg SiteData.keys res.shape
  rw [res.shape]
  exact ⟨rfl,rfl⟩

theorem Result.forward_clean (res : Result side j x y f) (rows : j.endpoints f) :
    Clean (layer f j x y a b) x := by
  have lo : x.lo = j.lo := congrArg SiteData.lo res.forward
  have hi : x.hi = j.hi := congrArg SiteData.hi res.forward
  have l := rows.1.mono (res.contains (a:=a) (b:=b))
  have r := rows.2.1.mono (res.contains (a:=a) (b:=b))
  refine ⟨⟨.nil,a,Finmap.lookup_insert _⟩,lo.symm ▸ l.1,hi.symm ▸ r.1,?_,?_,
    congrArg SiteData.closed res.forward,?_⟩
  · rw [lo,hi]
    exact fun d m => m.elim (l.2 d) (r.2 d)
  · intro i v lk
    exact Divide.include_insert (res.new _) _ _ _ (Divide.include_insert res.fresh _ _ _
      (TieBookWrapper.rightRead res.right (TieBookWrapper.leftRead lk)))
  rw [res.contents]
  exact ⟨_,res.join⟩

theorem Result.enqueue (res : Result side j x y f) (rows : j.endpoints f)
    {ys : List SiteData} (tail : Worklist f ys)
    (link : b = front (ys.map SiteData.addr)) : Worklist (layer f j x y a b) (y::ys) := by
  have ne : y.addr ≠ x.addr := fun h => res.new (j.row y b) (Finmap.mem_insert.mpr (.inl h.symm))
  have lo := rows.2.2.1.mono (res.contains (a:=a) (b:=b))
  have hi := rows.2.2.2.mono (res.contains (a:=a) (b:=b))
  refine ⟨⟨.nil,.nil,j.startL,j.startR,.nil,.nil,?_,?_,?_⟩,Worklist_mono tail res.contains⟩
  · rw [← link]
    exact (Finmap.lookup_insert_of_ne _ ne).trans (Finmap.lookup_insert _)
  · rw [res.candidate.1];exact lo.1
  rw [res.candidate.2.1];exact hi.1

end Fusion

end DCH.Unified.Merger.DisjointCoreTwoPhase
