module
public import DCH.Unified.Merger.DisjointCoreWindow.LateLink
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
variable {y : Store R_win 10} {core : Heap}

theorem marked_outside {rec_ : IncidentRec} {l : Store R_win 10}
    (link : MarkedLink x a lo hi xs l t rec_ w f)
    (n : DisjointCoreFront.Neighbors x b a lo hi) :
    ∃ core, Split t.heap core f ∧ ∀ i ∈ w, OutsideLane x i →
      (false = true ∨ i ≠ rec_.addr) → core.lookup i = w.lookup i := by
  obtain ⟨k,vs,e,joined,_,part,_⟩ := link.result
  have sub : [lo,a.pivot,hi] ⊆ x.all := fun _ m => inAll (anchor_lane n m)
  refine ⟨_,part,?_⟩
  intro i m off fresh
  have away (z : Loc) (mz : z ∈ [lo,a.pivot,hi]) : Avoids i (pins z) ∧ i ≠ z.cache :=
    ⟨⟨fun e => off (e.symm ▸ loc_key (sub mz)),fun e => off (e.symm ▸ node_key (sub mz))⟩,
      fun e => off (e.symm ▸ cache_key (sub mz))⟩
  obtain ⟨⟨loc,node⟩,cache⟩ := away a.pivot (by simp)
  change i ≠ a.pivot.addr at loc
  change i ≠ a.pivot.node at node
  have eq : (stripped a rec_ w).lookup i = w.lookup i := by
    rw [stripped,Anchors.rest,Finmap.lookup_erase_ne loc,Finmap.lookup_erase_ne cache,
      Finmap.lookup_erase_ne node,Finmap.lookup_erase_ne (fresh.resolve_left (by decide))]
  have old : i ∈ stripped a rec_ w := by rw [Finmap.mem_iff,eq];exact Finmap.mem_iff.mp m
  exact (joined.ends.away (away lo (by simp)).1 (away hi (by simp)).1
    (fun _ m => joined.old_away old m)).trans ((Finmap.lookup_union_right (fun hit => joined.dis _ hit old)).trans eq)

theorem selection_after
    (st : CleanState D r I K u cost b p pkt h f x a lo hi v s w saved tab)
    (post : AfterLink x a lo hi xs s t (scrubIncident v (tab a.pivot)) w (saved ∪ f)) :
    ∀ i, selected t i ↔ selected v i := by
  have keep (j : Port) (m : j ∈ sitePorts) : (windowBank t).reg j = (windowBank v).reg j := by
    have high : ∀ j ∈ sitePorts, 24 ≤ j.val ∧ j ≠ 34 := by decide
    exact (post.reload _ (high j m).1 (high j m).2).trans (st.regs j (ports_safe j m))
  intro i
  rw [← port_selection,← port_selection,List.map_congr_left (l:=sitePorts) keep]

structure MarkedFrame (x : Data) (a : Anchors) (lo hi : Loc) (r : ℕ)
    (t : Store R_win 10) (tab : IncidentTable) (core : Heap) : Prop where
  indices : SurvivingIndices x tab a.pivot false t core
  chains : Chains core (exteriorIds t x)
  root : core.lookup r = some (writeHeads (headerRow x) (exteriorIds t x))
  ready : CutList.Ready r x a lo hi t core

theorem marked_frame
    (st : CleanState D r I K u cost b p pkt h f x a lo hi v s w saved tab)
    (post : AfterLink x a lo hi xs s t (scrubIncident v (tab a.pivot)) w (saved ∪ f)) :
    ∃ core, Split t.heap core (retained x a ∪ (saved ∪ f)) ∧ MarkedFrame x a lo hi r t tab core := by
  obtain ⟨_,_,_,_,_,_,_,live,log,idx,det,stable,_⟩ := st.history
  obtain ⟨_,_,_,_,prep,_⟩ := st.stage.history
  obtain ⟨_,link⟩ := post.linked
  obtain ⟨core,part,keep⟩ := marked_outside link prep.near
  have mp := inAll (anchor_lane prep.near (by simp : a.pivot ∈ [lo,a.pivot,hi]))
  have sel := selection_after st post
  have later (i) := (sel i).trans (keep_selected stable i).symm
  have index := surviving_indices (flip:=false) live log idx det mp sel keep
  obtain ⟨chains,root⟩ := surviving_archives (flip:=false) live log idx det mp later keep
  obtain ⟨z,data,back⟩ := st.stage.readback.2
  have same (j : Fin 89) : (detailBank t).reg j = z.reg j :=
    (post.reload (Fin.natAdd 35 j) (by simp;omega) (by simp [Fin.ext_iff];omega)).trans
      ((st.regs (Fin.natAdd 35 j) (by simp;omega)).trans (congrFun back j))
  refine ⟨core,part,index,chains,root,fun d => ?_,separated live.graph t,
    (post.reload 31 (by decide) (by decide)).trans ((st.regs 31 (by decide)).trans st.stage.root),
    (same 10).trans data.neighborhood.left.1,(same 11).trans data.neighborhood.center.1,
    (same 12).trans data.neighborhood.right.1⟩
  refine Deck.make (deck_ids live.graph t d) (deck_points index d)
    ⟨_,root,by rw [cleaned_addrs];cases d <;> rfl⟩ ?_
  intro i lt
  have m : i < (x.cuts d).length := by simpa [cleanedCuts] using lt
  let c := (x.cuts d)[i]
  have mc : c ∈ x.cuts d := List.getElem_mem m
  obtain ⟨⟨before,tail,rd,post⟩,_⟩ := idx.shortcut d c mc
  have eq := Option.some.inj (rd.symm.trans (cut_row live log mc ((live.graph.lanes d).cut _ m).2.2))
  have ct : Scrubbing.tag x tab c.addr = some true := by simp [Scrubbing.tag,inCuts mc]
  obtain ⟨lane,off⟩ := tag_index_off live log (ct.trans_ne (by simp))
  have lk := (det.same _ (fun e => off (.inl e)) (fun e => off (.inr e))).trans post
  have ne : c.addr ≠ (tab a.pivot).addr := by
    intro e;rw [e,tag_incident live log mp] at ct;contradiction
  have omitEq : omitSite t = omitSite v := by funext q;cases q <;> simp [omitSite,sel]
  have elem : (cleanedCuts x t d)[i] = scrubCut v c := by
    have e : (cleanedCuts x t d)[i] = scrubCut t c := List.getElem_map ..
    rw [e,scrubCut,scrubCut,omitHits,omitHits,omitEq]
  rw [cleaned_addrs,elem,← show before = prev ((x.cuts d).map Cut.addr) i from congrFun eq 7,
    ← show tail = next ((x.cuts d).map Cut.addr) i from congrFun eq 2]
  exact (keep _ (Finmap.mem_of_lookup_eq_some lk) lane (.inr ne)).trans lk

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
