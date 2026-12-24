module
public import DCH.Unified.Merger.DisjointCoreWindow.QueueRows
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open DCH.JoinDelete.Physical (Directory)
open ArchivePath WindowQueue

def queueSites (x : Data) (t : Store R_win 10) := (extracted t x.both).map unowned

structure QueueInput (x : Data) (t : Store R_win 10) (core : Heap) : Prop where
  rows : ∀ z ∈ queueSites x t, Ready core z
  nd : ((queueSites x t).map SiteData.addr).Nodup
  loaded : ∀ j ∈ sitePorts, (windowBank t).reg j = .nil ∨
    ∃ i ∈ (queueSites x t).map SiteData.addr, (windowBank t).reg j = .ptr i
  selected : ∀ i ∈ (queueSites x t).map SiteData.addr, Word.ptr i ∈ sitePorts.map (windowBank t).reg

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f : Heap} {s t : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc}

theorem queue_addresses (x : Data) (t : Store R_win 10) :
    (queueSites x t).map SiteData.addr = (extracted t x.both).map SiteData.addr := by
  rw [queueSites,List.map_map];rfl

structure QueueFrame (x : Data) (r : ℕ) (b flip : Bool) (a : Anchors) (lo hi : Loc)
    (t : Store R_win 10) (core saved : Heap) : Prop where
  header : core.lookup r = some (writeHeads (headerRow x) (exteriorIds t x))
  indices : ∃ tab, SurvivingIndices x tab a.pivot flip t core
  tape : ∃ es params A B, SavedTape saved ((mainBank t).reg 19) es ∧
    TieBookWrapper.Padded A B ∧ Certificate params B x ∧
    ∀ view : SpliceView, view.old = a.pivot.eval params →
      view.leftEnd = some (lo.eval params) → view.rightEnd = some (hi.eval params) →
      (∀ e ∈ savedEntries x lo a.pivot hi params B view, e ∈ (es.map cells).map projected) ∧
      (damageSites x b lo a.pivot hi (cutsNear x params B b view)).card ≤ 32 ∧
      ∀ i, Word.ptr i ∈ sitePorts.map (windowBank t).reg ↔
        i ∈ damageSites x b lo a.pivot hi (cutsNear x params B b view)

theorem CleanSplice.queue_ready
    (out : CleanSplice D r I K u cost b p xs J G flip pkt h f x a lo hi t) (chords : Chords x b) :
    ∃ core saved, Split t.heap core (saved ∪ f) ∧ saved.Disjoint f ∧
      QueueInput x t core ∧ Chains core (exteriorIds t x) ∧ QueueFrame x r b flip a lo hi t core saved := by
  obtain ⟨v,s,y,w,saved,tab,st,made,joined,head,eq⟩ := out.state
  obtain ⟨_,_,_,_,ready,_⟩ := st.stage.history
  obtain ⟨old,g,base,k,z,q,_,live,log,idx,det,regs,params,A,B,pad,cert,snap⟩ := st.history
  obtain ⟨core,part,keep⟩ := joined.outside ready.near
  have mp : a.pivot ∈ x.all := inAll (anchor_lane ready.near (by simp))
  have sel (i) := (out.selection i).trans (st.stage.selection i).symm
  obtain ⟨chains,header⟩ := surviving_archives (flip:=flip) live log idx det mp
    (fun i => (sel i).trans (keep_selected regs i).symm) keep
  rw [← head] at snap
  obtain ⟨es,tape,covers⟩ := snap.covers live.graph pad cert ready.near
  have frame : QueueFrame x r b flip a lo hi t core saved := by
    refine ⟨header,⟨tab,surviving_indices live log idx det mp sel keep⟩,es,params,A,B,tape,pad,cert,?_⟩
    intro view old west east
    exact ⟨covers view old west east,affected_card live ready.logic (cert.directions b)
      (anchor_lane ready.near) view,affected_cover live.graph pad cert chords ready.near out.selection west old east⟩
  refine ⟨core,saved,part,st.apart,⟨?_,?_,?_,?_⟩,chains,frame⟩
  · intro u m
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp m
    obtain ⟨m,hit⟩ := (extracted_iff out.selection).mp mu
    exact ready_rows (flip:=flip) live log idx det mp keep m (fun o own =>
      Finset.mem_image.mpr ⟨o,owned_damage live.graph cert m own hit,rfl⟩)
  · have nd := ArchivePath.unique live.graph
    rw [both_eq] at nd
    rw [queue_addresses]
    exact (List.filter_sublist.map _).nodup nd
  · intro j mj
    have same : (windowBank t).reg j = (windowBank v).reg j := by
      have old := st.regs j (ports_safe _ mj)
      refine Eq.trans ?_ old
      rcases List.mem_append.mp mj with m|m
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
        exact (joined.regs (headerPort i) (by fin_cases i <;> decide) (by fin_cases i <;> decide)).trans
          (made.ports.other (headerPort i) (by simp [headerPort];omega)
            (.inr (by simp [headerPort])) (by simp [headerPort];omega))
      have lower : 35 ≤ j.val := (show ∀ i ∈ affectedPorts, 35 ≤ i.val by decide) j m
      let i : Fin 89 := ⟨j.val-35,by omega⟩
      rw [show j = Fin.natAdd 35 i from Fin.ext (by simp [i];omega)]
      exact congrFun eq i
    rcases port_input st.stage _ mj with nil|⟨i,m,rd⟩
    · exact .inl (same.trans nil)
    rw [both_eq] at m
    obtain ⟨u,n,rfl⟩ := List.mem_map.mp m
    have hit := (port_selection (s:=t) u.addr).mp (List.mem_map.mpr ⟨j,mj,same.trans rd⟩)
    rw [queue_addresses]
    exact .inr ⟨_,List.mem_map_of_mem (List.mem_filter.mpr ⟨n,decide_eq_true hit⟩),same.trans rd⟩
  rw [queue_addresses]
  intro i m
  obtain ⟨u,n,rfl⟩ := List.mem_map.mp m
  exact (port_selection _).mpr (of_decide_eq_true (List.mem_filter.mp n).2)

end DCH.Unified.Merger.DisjointCoreWindow
