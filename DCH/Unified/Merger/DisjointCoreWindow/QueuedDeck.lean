module
public import DCH.Unified.Merger.DisjointCoreWindow.DeckErase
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

open DCH.JoinDelete.Physical (Directory)
open Scrubbing

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f : Heap} {s v t : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc} {zs : List SiteData}

def cleanedCuts (x : Data) (s : Store R_win 10) (d : Bool) :=
  (x.cuts d).map (scrubCut s)

theorem cleaned_addrs (x : Data) (s : Store R_win 10) (d : Bool) :
    (cleanedCuts x s d).map Cut.addr = (x.cuts d).map Cut.addr := by
  rw [cleanedCuts,List.map_map];rfl

theorem cleaned_ids (x : Data) (s : Store R_win 10) (d : Bool) :
    (cleanedCuts x s d).flatMap Cut.ids = (x.cuts d).flatMap Cut.ids := by
  rw [cleanedCuts,List.flatMap_map];rfl

theorem deck_ids {k} (graph : Graph x r k) (s : Store R_win 10) (d : Bool) :
    (r :: (cleanedCuts x s d).flatMap Cut.ids).Nodup := by
  rw [cleaned_ids]
  obtain ⟨root,nd⟩ := List.nodup_cons.mp graph.unique
  have cuts := (List.nodup_append.mp (List.nodup_append.mp nd).1).2.1
  rw [List.flatMap_append] at cuts
  refine List.nodup_cons.mpr ⟨fun m => root (List.mem_append_left _ (List.mem_append_right _ ?_)),?_⟩
  · obtain ⟨c,mc,n⟩ := List.mem_flatMap.mp m
    exact List.mem_flatMap.mpr ⟨_,Cut.both mc,n⟩
  cases d
  · exact (List.nodup_append.mp cuts).1
  exact (List.nodup_append.mp cuts).2.1

theorem deck_points {core tab} {p : Loc} (index : SurvivingIndices x tab p flip t core) (d : Bool)
    (c : Cut) (m : c ∈ cleanedCuts x t d) :
    core.lookup c.left.cache = some (cutPointRow c.left.point) ∧
    core.lookup c.right.cache = some (cutPointRow c.right.point) := by
  obtain ⟨u,n,rfl⟩ := List.mem_map.mp m
  exact index.points d u n

theorem splice_read
    (out : CleanSplice D r I K u cost b p xs J G flip pkt h f x a lo hi v)
    (d : Bool) (i : ℕ) (lt : i < (x.cuts d).length) :
    let c := (x.cuts d)[i]
    let ids := (x.cuts d).map Cut.addr
    v.heap.lookup c.addr = some (cutRow (scrubCut v c) (prev ids i) (next ids i)) := by
  obtain ⟨y,s,_,_,_,tab,st,_,joined,_⟩ := out.state
  obtain ⟨_,_,_,_,_,_,_,live,log,idx,det,_⟩ := st.history
  obtain ⟨_,_,_,_,ready,_⟩ := st.stage.history
  obtain ⟨_,part,keep⟩ := joined.outside ready.near
  let c := (x.cuts d)[i]
  have m : c ∈ x.cuts d := List.getElem_mem lt
  have lk := cut_row live log m ((live.graph.lanes d).cut _ lt).2.2
  obtain ⟨⟨before,tail,rd,post⟩,_⟩ := idx.shortcut d c m
  have eq := Option.some.inj (rd.symm.trans lk)
  have ct : tag x tab c.addr = some true := by simp [Scrubbing.tag,inCuts m]
  obtain ⟨lane,off⟩ := tag_index_off live log (ct.trans_ne (by simp))
  have same := det.same c.addr (fun e => off (.inl e)) (fun e => off (.inr e))
  have mem := Finmap.mem_of_lookup_eq_some (same.trans post)
  have ne : c.addr ≠ (tab a.pivot).addr := by
    have mp := inAll (anchor_lane ready.near (by simp : a.pivot ∈ [lo,a.pivot,hi]))
    intro e;rw [e,tag_incident live log mp] at ct;contradiction
  have sel (i) := (out.selection i).trans (st.stage.selection i).symm
  have omitEq : omitSite v = omitSite y := by funext q;cases q <;> simp [omitSite,sel]
  have scrub : scrubCut v c = scrubCut y c := by rw [scrubCut,scrubCut,omitHits,omitHits,omitEq]
  dsimp only
  rw [scrub,← show before = prev ((x.cuts d).map Cut.addr) i from congrFun eq 7,← show tail = next ((x.cuts d).map Cut.addr) i from congrFun eq 2]
  exact part.read ((keep _ mem lane (.inr ne)).trans (same.trans post))

theorem queued_decks
    (out : CleanSplice D r I K u cost b p xs J G flip pkt h f x a lo hi v)
    (q : Queued x r b flip a lo hi v t f zs) {core saved : Heap}
    (sp : Split t.heap core (saved ∪ f)) (frame : QueueFrame x r b flip a lo hi t core saved)
    (d : Bool) : Deck core r d (cleanedCuts x t d) := by
  obtain ⟨_,_,_,_,_,_,st,_⟩ := out.state
  obtain ⟨_,_,_,_,_,_,_,live,_⟩ := st.history
  refine Deck.make (deck_ids live.graph t d) (deck_points frame.indices.choose_spec d)
    ⟨_,frame.header,by rw [cleaned_addrs];cases d <;> rfl⟩ ?_
  intro i lt
  have m : i < (x.cuts d).length := by simpa [cleanedCuts] using lt
  have rd := splice_read out d i m
  have post := q.preserve rd (.inr (by
    intro z
    change optPtr ((scrubCut v (x.cuts d)[i]).hitSites 3) ≠ .scalar z
    cases (scrubCut v (x.cuts d)[i]).hitSites 3 <;> simp [optPtr]))
  obtain ⟨_,index⟩ := frame.indices
  obtain ⟨_,_,lk,_⟩ := index.shortcut d _ (List.getElem_mem m)
  have omitEq : omitSite t = omitSite v := by
    funext z;cases z <;> simp [omitSite,keep_selected q.keep]
  have scrub (c) : scrubCut v c = scrubCut t c := by
    rw [scrubCut,scrubCut,omitHits,omitHits,omitEq]
  rw [scrub] at post
  rw [cleaned_addrs]
  have elem : (cleanedCuts x t d)[i] = scrubCut t (x.cuts d)[i] := List.getElem_map ..
  rw [elem]
  exact lk.trans ((sp.read lk).symm.trans post)

end CutList

end DCH.Unified.Merger.DisjointCoreWindow
