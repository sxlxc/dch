module

public import DCH.Unified.Merger.PhysMergerImpl.Restore
public import DCH.Unified.Merger.MergerInit.Gates
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerImpl
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Link
open PointerBridgeSearch
open SymbolicBridgeSearch (SymSearchChain)

open PerturbBridge
open MergerInit (source)
open MergerReplace.Search (atAddr model)

variable {I : Inputs} {side : Bool} {p : Point} {L : List Point}

theorem source_split (legal : I.Legal) (edit : LegalReplace I side p L) :
    ∃ us vs : List TaggedPoint, 0 < us.length ∧ 0 < vs.length ∧
      source I side = us ++ ⟨p,Seed.label side⟩ :: vs ∧
      source (I.replace side p L) side =
        us ++ L.map (fun q => TaggedPoint.mk q (Seed.label side)) ++ vs ∧
      ∃ a b, ∃ (pre : List Point), us = a :: b :: pre.map (fun q => TaggedPoint.mk q (Seed.label side)) ∧
        ∀ q ∈ pre, q.1 < p.1 := by
  obtain ⟨pre,post,cut⟩ := List.append_of_mem edit.present
  have inc := (BaseChain.of_canonical (legal.side_canonical side)).increasing
  rw [cut] at inc
  have fresh : p ∉ pre := fun m =>
    ((List.pairwise_append.mp inc).2.2 _ m _ List.mem_cons_self).false
  have after : (I.replace side p L).side side = pre ++ L ++ post := by
    have eq : (I.replace side p L).side side = DCH.Merger.splice p L (I.side side) := by
      cases side <;> rfl
    rw [eq,cut,splice_at _ _ _ _ fresh]
  let outerLayer := if side then Tie.Layer.hidden else Tie.Layer.outer
  let innerLayer := if side then Tie.Layer.gate else Tie.Layer.inner
  refine ⟨guardPt outerLayer false :: guardPt innerLayer false ::
      pre.map (fun q => ⟨q,Seed.label side⟩),
    post.map (fun q => ⟨q,Seed.label side⟩) ++ [guardPt innerLayer true,guardPt outerLayer true],
    by simp,by simp,?_,?_,_,_,pre,rfl,fun _ m =>
      (List.pairwise_append.mp inc).2.2 _ m _ List.mem_cons_self⟩
  all_goals cases side <;> simp only [Inputs.side,Bool.false_eq_true,↓reduceIte] at cut after <;>
    simp [source,west,east,wrap,outerLayer,innerLayer,cut,after,Seed.label,List.append_assoc]

/-- A search cursor is an address, with the matching point certified by
the list split. The frame can contain all the other merger components. -/
theorem padded_runs {s : Mem} {h f : Rows 10} {ls rs : List ℕ} {v : ℕ} {j : Links}
    {us vs : List TaggedPoint} {d : Directory} {ads : List ℕ}
    (before : 0 < us.length) (after : 0 < vs.length)
    (old : source I side = us ++ ⟨p,Seed.label side⟩ :: vs)
    (new : source (I.replace side p L) side =
      us ++ L.map (fun q => TaggedPoint.mk q (Seed.label side)) ++ vs)
    (chain : Bypass.Chain h (source I side) (ls ++ v :: rs))
    (stored : PtrChainStored h (atAddr (ls ++ v :: rs)) (model (source I side)) j)
    (clear : Clear (model (source I side)) j us.length)
    (left : ls.length = us.length) (heap : s.heap = h ∪ f) (sep : h.Disjoint f)
    (cur : s.reg 0 = .ptr v) (base : DirStored10 d f (I.points ∪ L.toFinset))
    (pkt : Packet10 d f (s.reg 1) L ads) :
    ∃ t g bs, (splice (Seed.label side)).Runs s t (25*L.length+13) (s.size+L.length) ∧
      t.reg 9 = s.reg 9 ∧ t.heap = g ∪ f ∧ g.Disjoint f ∧ v ∉ t.heap ∧
      Bypass.Chain g (source (I.replace side p L) side) (ls ++ bs ++ rs) ∧
      bs.length = L.length ∧ (∀ a ∈ bs, a ∉ h) ∧
      PtrChainStored g (atAddr (ls ++ bs ++ rs)) (model (source (I.replace side p L) side))
        (relink us.length L.length j) := by
  rw [old] at chain stored clear
  rw [new]
  exact restore_runs _ chain stored clear left before after heap sep cur
    (fun q m => base.1 q (Finset.mem_union_right _ (List.mem_toFinset.mpr m))) pkt

end Link

end DCH.Unified.Merger.PhysMergerImpl
