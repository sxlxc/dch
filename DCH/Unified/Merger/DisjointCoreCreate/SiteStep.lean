module
public import DCH.Unified.Merger.DisjointCoreCreate.SiteTable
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
open TieBookWrapper (Name volume Split)
open Bridge SymbolicCreate
namespace Log

variable {x : Data} {I J : Inputs} {d : Directory} {f h g : Heap} {s t y : Bank}
  {L : Lists} {u : Name} {p q : Loc} {τ : Params}

theorem transfer {xs ys : List Loc} (a : Path f xs) (b : Path h ys)
    (e : first xs = first ys) (sub : HeapSub f h) : Path f ys := by
  induction ys generalizing xs with
  | nil => trivial
  | cons v vs ih =>
    cases xs with
    | nil => contradiction
    | cons w ws =>
      have eq : w.addr = v.addr := Word.ptr.inj e
      obtain ⟨⟨r,l,n,_⟩,tail⟩ := a
      obtain ⟨⟨z,lk,m,h₁,h₂⟩,more⟩ := b
      rw [eq] at l
      have same := sub _ _ l
      rw [lk] at same
      cases Option.some.inj same
      exact ⟨⟨_,l,m,h₁,h₂⟩,ih tail more (n.symm.trans m)⟩

theorem extend {xs : List Loc} (a : Path f xs) (sub : HeapSub f h) : Path h xs := by
  induction xs with
  | nil => trivial
  | cons v vs ih =>
    obtain ⟨⟨r,l,e⟩,b⟩ := a
    exact ⟨⟨r,sub _ _ l,e⟩,ih b⟩

theorem Tables.step (a : Tables I x s.heap t L) (m : MarkedState d I f s x u h)
    (pr : Projection x I J τ) (link : (p,q) ∈ mixed x.hull)
    (left : (small t).reg 14 = .ptr p.addr) (right : (small t).reg 10 = .ptr q.addr) :
    ∃ z M, Find.visit.Runs t z (Find.rate*(3*(Find.rank J τ q-Find.rank J τ p)+2)+154)
      (t.size+6) ∧ Tables I x s.heap z M ∧ (edges M).Perm ((p,q)::edges L) ∧
      Find.kept t z p.side := by
  obtain ⟨g,k,sp,sep,active,other⟩ := a p.side
  have sub : HeapSub h t.heap := fun _ _ l => a.sub _ _ (m.part.read l)
  obtain ⟨z,go,out,keep⟩ := Find.find_runs (fun b => (m.body.lanes b).extend sub)
    m.body.hull (Find.plan pr link) left right (active.chain sp)
  obtain ⟨g',ss',part,new,eq⟩ := pushed active sp out
  refine ⟨z,Function.update L p.side ss',go,table (d:=p.side) part sep ?_ ?_,added _ _ _ _ eq,keep⟩
  · rw [Function.update_self];exact new
  rw [Function.update_of_ne (by cases p.side <;> decide : (!p.side) ≠ p.side),keep.other]
  exact other

end Log
end DCH.Unified.Merger.DisjointCoreCreate
