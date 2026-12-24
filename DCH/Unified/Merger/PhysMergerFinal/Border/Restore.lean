module
public import DCH.Unified.Merger.PhysMergerFinal.Border.Ordered
public import DCH.Unified.Merger.TwoPhaseEngine.LinkedSite
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Border
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion Refine Start.Decode
open GuardWindowBridge Schedule
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
  {W : EdgeWindows S (discretize T H)}
  {p q : SiteEnd S T H} {s : PayloadState S} {j : Refine.Job S T H} {tab : CandidateTable S}
  {os out : List Op} {rs : List (Report S T H)} {bs : List (StoredBand S T H)}
  {es : List (PhaseEvent S T H)} {zs : List SiteData} {events : List Event}

open CutList
variable {h g base : Heap} {ds : List Signal} {ys : List SiteData} {z : SiteData}


theorem no_extra (enc : Start.Decode.Order τ os bs out) (clean : Clear bs) :
    ∀ i ∈ os.map Op.addr, i ∈ os.filterMap Op.spare ∨ i ∈ (os.filterMap Op.parked).map SiteData.addr := by
  induction enc with
  | pause => simp [Op.addr,Op.spare,Op.parked]
  | select _ _ il ir =>
    intro i mem
    simp only [List.map_append,List.mem_append,List.map_cons,List.map_nil,List.mem_singleton,
      List.filterMap_append,List.filterMap_cons,Op.parked,Op.spare,List.filterMap_nil,Op.addr,
      List.append_nil] at mem ⊢
    rcases mem with (h|h)|rfl
    · have t := il (fun e f m => clean e f (List.mem_append_left _ m)) i h
      tauto
    · have t := ir (fun e f m => clean e f (List.mem_append_right _ m)) i h
      tauto
    simp
  | invert => exact (clean _ _ (List.mem_append_right _ List.mem_cons_self)).elim

def Accurate (os : List Op) (zs : List SiteData) : Prop :=
  ∀ i ∈ Start.Decode.names (os.map Signal.turn), i ∈ os.filterMap Op.spare ∨ i ∈ zs.map SiteData.addr

theorem accurate (forest : Start.Decode.Forest τ W [j] os rs)
    (above : Above (discretize T H) j) (park : os.filterMap Op.parked = zs) : Accurate os zs := by
  cases forest with
  | cons trace enc rest =>
    cases rest
    subst zs
    intro i m
    rw [Start.Decode.names,List.map_map] at m
    exact no_extra enc (ordinary trace above).1 i m

theorem region_after (reg : Region g base (os.filterMap Op.spare ++ zs.flatMap SiteData.ids))
    (acc : Accurate os zs) (away : Away g h (os.map Signal.turn))
    (keys : h.keys = g.keys \ (os.filterMap Op.spare).toFinset) :
    Region h base (zs.flatMap SiteData.ids) := by
  obtain ⟨_,nd,dis⟩ := List.nodup_append.mp reg.unique
  refine ⟨nd,fun i m => reg.free i (List.mem_append_right _ m),?_,?_⟩
  · intro i
    rw [←Finmap.mem_keys,keys,Finset.mem_sdiff,Finmap.mem_keys,reg.domain,List.mem_append,
      List.mem_toFinset]
    have other (m : i ∈ os.filterMap Op.spare) := reg.free i (List.mem_append_left _ m)
    have no (m : i ∈ os.filterMap Op.spare) (n : i ∈ zs.flatMap SiteData.ids) := dis _ m _ n rfl
    tauto
  intro i row rd
  refine (away i ?_).trans (reg.keep _ _ rd)
  intro m
  refine reg.free i ?_ (Finmap.mem_of_lookup_eq_some rd)
  rcases acc i m with k|k
  · exact List.mem_append_left _ k
  obtain ⟨w,mw,rfl⟩ := List.mem_map.mp k
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,mw,List.mem_cons_self⟩)

theorem new_header (stk : StackRows g ys) (m : z ∈ ys) :
    ∃ p q, g.lookup z.addr = some (siteRow z p q) := by
  induction ys with
  | nil => contradiction
  | cons a as_ ih =>
    rcases List.mem_cons.mp m with rfl|n
    · obtain ⟨p,k⟩ := stk.1
      exact ⟨p,_,k⟩
    exact ih stk.2 n

theorem restored (reg : Region g base (os.filterMap Op.spare ++ zs.flatMap SiteData.ids))
    (acc : Accurate os zs) (away : Away g h (os.map Signal.turn))
    (m : z ∈ zs) (ok : Clean g z) (hdr : ∃ p q, h.lookup z.addr = some (siteRow z p q)) :
    Clean h z := by
  obtain ⟨_,nd,off⟩ := List.nodup_append.mp reg.unique
  have fixed (i) (hit : i ∈ contentKeys z) : h.lookup i = g.lookup i := by
    refine away i (fun near => ?_)
    have keys : i ∈ zs.flatMap contentKeys := List.mem_flatMap.mpr ⟨_,m,hit⟩
    rcases acc i near with e|e
    · exact off _ e _ ((split_all zs).mem_iff.mpr (List.mem_append_right _ keys)) rfl
    obtain ⟨w,mw,rfl⟩ := List.mem_map.mp e
    exact (List.nodup_append.mp ((split_all zs).nodup_iff.mp nd)).2.2
      _ (List.mem_flatMap.mpr ⟨w,mw,List.mem_cons_self⟩) _ keys rfl
  refine ⟨hdr,(fixed _ (by simp [contentKeys])).trans ok.low,
    (fixed _ (by simp [contentKeys])).trans ok.high,?_,?_,ok.suspended⟩
  · intro l hit
    refine (fixed _ ?_).trans (ok.lines _ hit)
    rcases hit with lo|hi
    · simp [contentKeys,show z.lo.line = some l from lo]
    simp [contentKeys,show z.hi.line = some l from hi]
  intro i r read
  exact (fixed _ (List.mem_append_right _ (Finset.mem_toList.mpr
    (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some read))))).trans (ok.tree _ _ read)

end DCH.Unified.Merger.PhysMergerFinal.Border
