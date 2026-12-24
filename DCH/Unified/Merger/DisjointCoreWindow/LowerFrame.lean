module
public import DCH.Unified.Merger.DisjointCoreWindow.LowerMark
public import DCH.Unified.Merger.DisjointCoreWindow.MarkedFrame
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

theorem Lowered.outside {rec_ : IncidentRec}
    (post : Lowered x a lo hi rec_ s t w g) (mp : a.pivot ∈ x.all) :
    ∀ i ∈ w, OutsideLane x i → (true = true ∨ i ≠ rec_.addr) → g.lookup i = w.lookup i := by
  obtain ⟨q,_,rfl⟩ := post.shape
  intro i _ off _
  rw [loweredHeap,lowerRows,Finmap.lookup_insert_of_ne _ (show i ≠ a.pivot.addr from
    fun e => off (e.symm ▸ loc_key mp)),Finmap.lookup_insert_of_ne _ (show i ≠ a.pivot.node from
    fun e => off (e.symm ▸ node_key mp)),Finmap.lookup_insert_of_ne _ (show i ≠ a.pivot.cache from
    fun e => off (e.symm ▸ cache_key mp))]

theorem lower_ports
    (st : CleanState D r I K u cost b p pkt h f x a lo hi v s w saved tab)
    (post : Lowered x a lo hi (scrubIncident v (tab a.pivot)) s t w core) :
    ∀ j ∈ sitePorts, (windowBank t).reg j = (windowBank v).reg j := by
  intro j m
  have high : ∀ j ∈ sitePorts, 24 ≤ j.val ∧ j ≠ 34 := by decide
  exact (post.keep _ (ports_safe j m) (.inr (high j m).1) (high j m).2).trans (st.regs j (ports_safe j m))

theorem lower_selection
    (st : CleanState D r I K u cost b p pkt h f x a lo hi v s w saved tab)
    (post : Lowered x a lo hi (scrubIncident v (tab a.pivot)) s t w core) :
    ∀ i, selected t i ↔ selected v i := by
  intro i
  rw [← port_selection,← port_selection,List.map_congr_left (l:=sitePorts) (lower_ports st post)]

theorem lower_frame
    (st : CleanState D r I K u cost b p pkt h f x a lo hi v s w saved tab)
    (post : Lowered x a lo hi (scrubIncident v (tab a.pivot)) s t w core) :
    SurvivingIndices x tab a.pivot true t core ∧ Chains core (exteriorIds t x) ∧
      Ready r x a lo hi t core := by
  obtain ⟨_,_,_,_,_,_,_,live,log,idx,det,stable,_⟩ := st.history
  obtain ⟨_,_,_,_,prep,_⟩ := st.stage.history
  have mp := inAll (anchor_lane prep.near (by simp : a.pivot ∈ [lo,a.pivot,hi]))
  have keep := post.outside mp
  have sel := lower_selection st post
  have later (i) := (sel i).trans (keep_selected stable i).symm
  have index := surviving_indices (flip:=true) live log idx det mp sel keep
  obtain ⟨chains,root⟩ := surviving_archives (flip:=true) live log idx det mp later keep
  obtain ⟨z,data,back⟩ := st.stage.readback.2
  have same (j : Fin 89) : (detailBank t).reg j = z.reg j :=
    (post.keep (Fin.natAdd 35 j) (by simp;omega) (.inr (by simp;omega)) (by simp [Fin.ext_iff];omega)).trans
      ((st.regs (Fin.natAdd 35 j) (by simp;omega)).trans (congrFun back j))
  refine ⟨index,chains,fun d => ?_,separated live.graph t,
    (post.keep 31 (by decide) (by decide) (by decide)).trans ((st.regs 31 (by decide)).trans st.stage.root),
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
