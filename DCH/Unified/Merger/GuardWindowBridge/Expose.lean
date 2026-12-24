module

public import DCH.Unified.Merger.GuardWindowBridge.Walk
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindowBridge
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands GuardWindow
open FingerTree24Mut (Step)
open scoped Classical

namespace Arc
open PhysMergerWindow
open Arena (back front Thread)
variable {d : Directory} {I J : Inputs} {loc old : LocatorTable} {s : Mem}
    {pre post : List Point} {l r : Word}

def expose : CertRefine.Program :=
  .seq 8 (start.toRoutine 8) (.seq 8 loop (rCopy 6 0))

theorem expose_runs (a : Routes d J loc s.heap)
    (order : J.visible = pre ++ I.report J ++ post)
    (left : pre ⊆ I.visible) (right : post ⊆ I.visible)
    (stable : ∀ x ∈ I.visible, x ∈ J.visible → loc.locate x = old.locate x)
    (ls : Thread (Hull.links s.heap) .nil (pre.map old.locate) l)
    (rs : Thread (Hull.links s.heap) r (post.map old.locate) .nil)
    (prev : s.reg 10 = back (pre.map old.locate) .nil)
    (port : s.reg 12 = front (post.map old.locate) .nil)
    (endp : post = [] → s.reg 0 = back (J.visible.map loc.locate) .nil) :
    let cs := (I.report J).map (cell d loc)
    ∃ t, expose.Runs s t (14*(I.report J).length+19) s.size ∧
      t.reg 0 = head cs ∧ t.reg 10 = s.reg 10 ∧ t.reg 12 = s.reg 12 ∧
      Hull.Edit s.heap t.heap ((I.report J).map loc.locate) ∧
      Hull.Exposed d I J old pre post cs t.heap := by
  intro cs
  have lp : pre.map loc.locate = pre.map old.locate :=
    List.map_congr_left fun x m => stable x (left m) (by simp [order,m])
  have rp : post.map loc.locate = post.map old.locate :=
    List.map_congr_left fun x m => stable x (right m) (by simp [order,m])
  obtain ⟨u,go,h,cur,k,n,x,y⟩ := start_runs a order (by rw [rp];exact port) endp
  have a' : Routes d J loc u.heap := h.symm ▸ a
  obtain ⟨v,run,out,i,j,edit,src⟩ := walk (acc:=[]) (arc:=I.report J) (post:=post) a'
    (by simpa using order) cur (by rw [x,prev,lp]) n k trivial
  rw [List.append_nil] at out src
  rw [h] at edit
  have nd := distinct a
  rw [order,List.map_append,List.map_append,lp,rp] at nd
  obtain ⟨u₁,_,gap⟩ := List.nodup_append.mp nd
  have sep := (List.nodup_append.mp u₁).2.2
  let t := v.put 0 (v.reg 6)
  have size : u.size ≤ s.size := go.output_size
  have le := run.output_size
  refine ⟨t,(Routine.seq_runs 8 go (Routine.seq_runs 8 run (rCopy_runs v 6 0))).mono
    (by omega) (by omega),by simp [t,Store.put,out,cs],by simp +decide [t,Store.put,i,x],
    by simp +decide [t,Store.put,j,y],edit,left,right,order,?_,?_,src,⟨l,?_⟩,⟨r,?_⟩,?_⟩
  · simp [cs,cell,Function.comp_def]
  · intro c m
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp m
    rfl
  · exact ls.mono fun z m => by
      change Hull.links v.heap z = _
      simp only [Hull.links,DirectLinks.fieldAt,edit.outside z (fun e => sep z m z e rfl)]
  · exact rs.mono fun z m => by
      change Hull.links v.heap z = _
      have ne : z ∉ (I.report J).map loc.locate :=
        fun e => gap z (List.mem_append_right _ e) z m rfl
      simp only [Hull.links,DirectLinks.fieldAt,edit.outside z ne]
  intro q oldQ newQ
  obtain ⟨_,row,_,_,_,_,_,rd,base,_⟩ := (a.move edit).rows q newQ
  rw [stable q oldQ newQ] at rd
  exact ⟨row,rd,base⟩

end Arc

end DCH.Unified.Merger.GuardWindowBridge
