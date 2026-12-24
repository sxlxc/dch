module
public import DCH.Unified.Merger.SpineFront.LinkBank
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open Extract CutList
def splicePacket := Routine.seq (main 19) ((freePivot.toRoutine 0).bank R_win) wire

open CutList Extract
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : ArchivePath.State}
  {x : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  (post : PostSlab root I J K G u b flip p xs h f s owned ext x a lo hi rows l r)

variable {dst patch : Heap} {gone : Finset Cut} {m y : Full} {vs : List Loc} {pkt : Word}

include post
theorem PostSlab.splice (step : CutStep root x b gone (core y) (core m) owned ext dst (patch ∪ f))
    (cand : Candidates (bank (core m)) x lo a.pivot hi pkt)
    (ready : PacketReady x a lo hi xs patch vs m) (kf : patch.Disjoint f) :
    ∃ t idx e, splicePacket.Runs m t 44 m.size ∧
      Split t.heap owned (linked (patch ∪ stripped a idx dst) (pins lo) (pins hi) e ∪ f) ∧
      (linked (patch ∪ stripped a idx dst) (pins lo) (pins hi) e).Disjoint f ∧
      t.size + 4 = m.size ∧ (∀ i : Fin 140, i.val < 2 ∨ 4 < i.val →
        (core t).reg i = (core m).reg i) ∧
      Ends (mainBank (aux m)) patch (vs.map Loc.addr) (vs.map Loc.node) e ∧
      PivotCells a idx dst := by
  obtain ⟨_,_,tab,live,ov⟩ := post.input
  have cells := post.pivot_cells live ov step.change
  obtain ⟨part,dis⟩ := step.split.swap step.apart
  obtain ⟨z,one,out,size,keep⟩ := freePivot_runs cells part cand.pivotPtr
  let extra := m.extra (R:=140) (K:=R_win)
  let w : Full := z.extend extra
  have go := (freePivot.toRoutine 0).bank_runs extra one
  rw [show (core m).extend extra = m from Store.extend_base _] at go
  have back : core w = z := Store.base_extend ..
  have same : bank (core w) = bank (core m) := by
    rw [back]
    funext i
    exact keep (Fin.natAdd 124 i) (.inr (by simp;omega))
  obtain ⟨piece,sep⟩ := out.swap dis
  obtain ⟨div,apart,frame⟩ := patchSplit (t:=z) piece sep kf
  obtain ⟨total,ofr⟩ := div.swap apart
  have args : (ports w).reg = (mainBank (aux m)).reg := by
    funext i
    change w.reg (linkPort i) = _
    have eq (j : Fin R_win) : w.reg (scratch j) = m.reg (scratch j) := by
      have at_ (v : Full) : v.reg (scratch j) = v.reg (Fin.natAdd 140 j) := rfl
      rw [at_,at_ m]
      simp [w,Store.extend,extra,Store.extra]
    exact eq (win (Fin.castAdd 89 i))
  obtain ⟨e,ends⟩ := ready.ends
  have old : Split (mainBank (aux m)).heap patch (owned ∪ (dst ∪ f)) :=
    (patchSplit step.split step.apart kf).2.2
  have end' := relocateEnds (t:=ports w) old frame args ends
  obtain ⟨l,lk,ln⟩ := post.node_ptr (v:=lo) live ov step.change (by simp)
  obtain ⟨r,rk,rn⟩ := post.node_ptr (v:=hi) live ov step.change (by simp)
  obtain ⟨left,right⟩ := post.survivors live ov step.change
  have apart' := (rows_disjoint_union_right.mp frame.sep).2
  have add {p : Pair} (ok : p.live (stripped a (tab a.pivot) dst)) :
      p.live (patch ∪ stripped a (tab a.pivot) dst) :=
    ⟨Finmap.mem_union.mpr (.inr ok.1),Finmap.mem_union.mpr (.inr ok.2)⟩
  have dg := (rows_disjoint_union_right.mp apart').1
  obtain ⟨t,two,result,reg⟩ := wire_runs (s:=w) (same.symm ▸ cand) total
    (fun _ m => Finmap.mem_union.mpr (.inl m)) (TieBookWrapper.rightRead dg lk) ln
    (TieBookWrapper.rightRead dg rk) rn (add left) (add right) end' ((congrFun args 8).trans ready.nil)
  obtain ⟨sp,disj⟩ := result.swap ofr
  refine ⟨t,_,e,(Routine.seq_runs (main 19) go two).mono le_rfl (max_le le_rfl one.output_size),
    sp,disj,?_,?_,ends,cells⟩
  · rw [Store.size,result.size,linked_keys,←total.size]
    exact size
  rw [reg,back]
  exact keep

end DCH.Unified.Merger.SpineFront
