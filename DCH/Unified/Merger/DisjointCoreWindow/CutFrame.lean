module
public import DCH.Unified.Merger.DisjointCoreWindow.CutLinks
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath Scrubbing
open DCH.JoinDelete.Physical (Directory)

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f : Heap} {t : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc}

theorem CleanSplice.candidates
    (out : CleanSplice D r I K u cost b p xs J G flip pkt h f x a lo hi t) :
    t.reg (win 31) = .ptr r ∧ t.reg (win 45) = optPtr lo.shortcut ∧
    t.reg (win 46) = optPtr a.pivot.shortcut ∧ t.reg (win 47) = optPtr hi.shortcut := by
  obtain ⟨v,s,y,_,_,_,st,made,joined,_,eq⟩ := out.state
  obtain ⟨z,data,read⟩ := st.stage.readback.2
  have same (j : Fin 89) : (detailBank t).reg j = z.reg j :=
    (congrFun eq j).trans ((st.regs (Fin.natAdd 35 j) (by simp;omega)).trans (congrFun read j))
  exact ⟨(joined.regs 31 (by decide) (by decide)).trans
    ((made.ports.other 31 (by decide) (.inr (by decide)) (by decide)).trans
      ((st.regs 31 (by decide)).trans st.stage.root)),
    (same 10).trans data.neighborhood.left.1,(same 11).trans data.neighborhood.center.1,
    (same 12).trans data.neighborhood.right.1⟩

theorem CleanSplice.cutChains
    (out : CleanSplice D r I K u cost b p xs J G flip pkt h f x a lo hi t) :
    ∃ core saved, Split t.heap core (saved ∪ f) ∧ saved.Disjoint f ∧
      ∀ d, CutList.Chain core r (CutList.rootField d) ((x.cuts d).map Cut.addr) ∧
        (r :: (x.cuts d).map Cut.addr).Nodup := by
  obtain ⟨v,s,y,w,saved,tab,st,_,joined,_⟩ := out.state
  obtain ⟨old,g,base,k,z,q,_,live,log,idx,det,samePorts,_⟩ := st.history
  obtain ⟨_,_,_,_,ready,_⟩ := st.stage.history
  obtain ⟨core,part,keep⟩ := joined.outside ready.near
  have mp : a.pivot ∈ x.all := inAll (anchor_lane ready.near (by simp))
  have sel (i) := (out.selection i).trans (st.stage.selection i).symm
  have sel' (i) := (sel i).trans (keep_selected samePorts i).symm
  obtain ⟨_,root⟩ := surviving_archives (flip:=flip) live log idx det mp sel' keep
  refine ⟨core,saved,part,st.apart,fun d => ⟨?_,?_⟩⟩
  · apply CutList.of_rows ⟨_,root,by cases d <;> rfl⟩
    intro l i u e
    obtain ⟨row,rd,next⟩ := CutList.after_scrub live log idx d e
    have m : i ∈ (x.cuts d).map Cut.addr := by simp [e]
    obtain ⟨c,mc,rfl⟩ := List.mem_map.mp m
    have ct : Scrubbing.tag x tab c.addr = some true := by simp [Scrubbing.tag,inCuts mc]
    obtain ⟨lane,away⟩ := tag_index_off live log (ct.trans_ne (by simp))
    have same := det.same c.addr (fun e => away (.inl e)) (fun e => away (.inr e))
    have mem := Finmap.mem_of_lookup_eq_some (same.trans rd)
    have ne : c.addr ≠ (tab a.pivot).addr := by
      intro e;rw [e,tag_incident live log mp] at ct;contradiction
    exact ⟨_,(keep _ mem lane (.inr ne)).trans (same.trans rd),next⟩
  obtain ⟨off,nd⟩ := List.nodup_cons.mp live.graph.unique
  have all := (List.nodup_append.mp (List.nodup_append.mp nd).1).2.1
  have all := (Cut.addr_sub _).nodup all
  rw [List.map_append] at all
  apply List.nodup_cons.mpr
  constructor
  · intro m
    obtain ⟨c,mc,eq⟩ := List.mem_map.mp m
    apply off
    rw [← eq]
    exact List.mem_append_left _ (List.mem_append_right _ ((Cut.addr_sub _).subset (inCuts mc)))
  cases d
  · exact (List.nodup_append.mp all).1
  exact (List.nodup_append.mp all).2.1

end DCH.Unified.Merger.DisjointCoreWindow
