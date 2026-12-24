module
public import DCH.Unified.Merger.DisjointCoreCreate.SiteTargets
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

def attach (x : Data) (L : Lists) := {x with archive := L, presentation := none}

theorem asFacts {b k w} (side : Side I x b k w (L b)) (sub : HeapSub k g) :
    ∀ z ∈ L b, Facts (attach x L) b g z := by
  intro z m
  have c := facts side.items m
  have eq (i) (n : i ∈ z.ids.tail) : g.lookup i = k.lookup i := by
    have mem : i ∈ k.keys := by
      rw [side.stack.inv.keys];exact List.mem_toFinset.mpr (member m n)
    obtain ⟨_,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp mem)
    exact (sub _ _ lk).trans lk.symm
  have a := c.move eq
  exact ⟨a.low,a.high,a.closed,fun o e =>
    ⟨(a.owner _ e).1,by
      obtain ⟨own,pol,empty,lines⟩ := (a.owner _ e).2
      obtain ⟨l,r,i,j,k,a₁,a₂,a₃,a₄,a₅,pt⟩ := lines
      exact ⟨own,pol,empty,l,r,i,j,k,a₁,a₂,a₃,a₄,a₅,pt.mixed,pt.left,pt.right,pt.low,pt.high,pt.rise⟩⟩,a.sub,fun e => a.span e,a.keys,a.tree,a.storage,a.reserve⟩

theorem layout (m : MarkedState d I f s x u h) (a : Tables I x s.heap t L) :
    ∃ g, Split t.heap g f ∧ HeapSub h g ∧ Inventory g (attach x L).bodyIds ∧
      Files (attach x L) g := by
  obtain ⟨l,r,part,sep,left,right⟩ := a false
  rw [m.part.eq] at part sep
  obtain ⟨lr,lf⟩ := rows_disjoint_union_right.mp part.sep
  obtain ⟨lh,lf⟩ := rows_disjoint_union_right.mp lf
  obtain ⟨rh,rf⟩ := rows_disjoint_union_right.mp sep
  have away := rows_disjoint_union_right.mpr ⟨lr,lh⟩
  have lsub : HeapSub l (l ∪ (r ∪ h)) := fun _ _ => TieBookWrapper.leftRead
  have rsub : HeapSub r (l ∪ (r ∪ h)) :=
    fun _ _ e => TieBookWrapper.rightRead away (TieBookWrapper.leftRead e)
  have eq : (attach x L).bodyIds = x.bodyIds ++
      ((L false).flatMap SiteData.ids ++ (L true).flatMap SiteData.ids) := by
    simp [Data.bodyIds,Data.ids,Data.both,attach,m.empty,Data.all]
  have inv := Inventory.from_keys m.body.cover m.body.unique
  refine ⟨l ∪ (r ∪ h),⟨by rw [part.eq,Finmap.union_assoc,Finmap.union_assoc],
    rows_disjoint_union_left.mpr ⟨lf,rows_disjoint_union_left.mpr ⟨rf,m.part.sep⟩⟩⟩,
    (fun _ _ e => TieBookWrapper.rightRead away (TieBookWrapper.rightRead rh e)),⟨?_,?_⟩,?_,?_⟩
  · rw [eq,Finmap.keys_union,Finmap.keys_union,left.stack.inv.keys,right.stack.inv.keys,inv.keys,
      List.toFinset_append,List.toFinset_append];ac_rfl
  · rw [eq,rows_union_card away,rows_union_card rh,left.stack.inv.count,right.stack.inv.count,
      inv.count,List.length_append,List.length_append,Bool.not_false];omega
  · intro b
    cases b
    · exact ⟨_,left.stack,lsub⟩
    exact ⟨_,right.stack,rsub⟩
  intro b
  cases b
  · exact asFacts (L:=L) left lsub
  exact asFacts (L:=L) right rsub

end Log
end DCH.Unified.Merger.DisjointCoreCreate
