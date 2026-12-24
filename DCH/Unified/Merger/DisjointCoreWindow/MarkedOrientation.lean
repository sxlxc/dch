module
public import DCH.Unified.Merger.DisjointCoreWindow.DefinitionLive
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace CutList

open SymbolicApply Scrubbing TaggedLane Filter
open DCH.JoinDelete.Physical (Directory)

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b : Bool} {p : Point} {xs : List Point} {h f w saved : Heap} {s v t : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc} {tab : IncidentTable}
variable {z y : Store R_win 10} {core g : Heap} {gone : Finset Cut}

theorem marked_orientation
    (st : CleanState D r I K u cost b p pkt h f x a lo hi v s w saved tab)
    (post : AfterLink x a lo hi xs s t (scrubIncident v (tab a.pivot)) w (saved ∪ f))
    (frame : MarkedFrame x a lo hi r t tab core) (clip : Clipped r x b gone t z core g)
    (eq : ∀ᶠ τ in levels, gone = expired x τ b ((painted τ J G).side b).toFinset)
    (model : CleanSplice D r I K u cost b p xs J G false pkt h f x a lo hi y)
    (edit : PerturbedEdit I K b p xs J G false) (chords : Chords x b) :
    OrientedHits x ∧ FacingClear x b a.pivot z ∧ NoExterior x z b gone := by
  obtain ⟨_,_,_,_,prep,_⟩ := st.stage.history
  obtain ⟨_,_,_,_,_,_,_,live,_,_,_,_,_,_,_,pad,cert,_⟩ := st.history
  have sel := keep_selected (s:=z) (v:=t) (fun i _ => clip.regs i)
  have old (i) := (selection_after st post i).trans (st.stage.selection i)
  have final (i) := (sel i).trans (old i)
  have orient := orientedHits prep.logic
  refine ⟨orient,?_,?_⟩
  · intro q mq e me kind l ml i mi j mj
    obtain ⟨m,off⟩ := List.mem_filter.mp mq
    have miss : ¬ selected z q.addr := of_decide_eq_true off
    exact not_or.mp (fun touch => miss ((port_selection _).mp
      (affected_oriented orient live.graph pad cert chords prep.near final m me kind ml mi mj touch)))
  obtain ⟨τ,⟨_,tst,_⟩,exact_⟩ := ((splice_geometry model edit).and eq).exists
  intro c mc q mq hit
  rw [exact_] at mc
  have mem := List.mem_toFinset.mp (Finset.mem_filter.mp mc).1
  obtain ⟨_,_,empty,_⟩ := model.expired_cut tst.direction tst.old tst.valid mc
  obtain ⟨_,_,_,perm⟩ := frame.indices.shortcut b c mem
  have mq' : q ∈ exterior t (x.archive (!b)) := by simpa only [exterior,sel] using mq
  have inside := perm.mem_iff.mpr (mem_hitList.mpr ⟨q,mq',rfl,hit⟩)
  have same : omitSite t = omitSite y := by
    funext o;cases o <;> simp [omitSite,old,model.selection]
  have e : scrubCut t c = scrubCut y c := by rw [scrubCut,scrubCut,omitHits,omitHits,same]
  rw [e,empty] at inside
  obtain ⟨_,mw,hw⟩ := List.mem_filterMap.mp inside
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mw
  contradiction

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
