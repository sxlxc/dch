module

public import DCH.Parametric.ErasureStages
public import DCH.Parametric.InsertionBudget
import Mathlib.Tactic

/-! Legality for both physical calls of an exposed deletion. The
secondary population immediately before the final external removal
can retain the deleted ticket, so that removal is bounded using the
post-edit published catalog and the prior ticket pool. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic Tournament ChainTree IntervalTree IntervalTree.Maintenance Cslib.Algorithms.Lean
open scoped Classical
variable {V : Type} {E : ℕ→ℕ}

theorem window_stage {g h} (hg : 2≤g) (hp : VerticalHeap V E) (point : ℕ→Point) (tag : Point→ℕ) (s : Mutable V)
    (vs ws : List (View h)) (pool : Finset ℕ) (stage : Stage g hp point tag s pool (payloads vs))
    (inj : Set.InjOn point pool) (sep : separate vs) (postSep : separate ws)
    (ad : Admits point tag pool vs) (nextAd : Admits point tag pool ws)
    (frame old born : List Payload) (prior : (payloads vs).Perm (frame++old)) (now : (payloads ws).Perm (frame++born)) :
    Stage g hp point tag (transact hp point tag g s (reportHandles tag old) born).ret pool (payloads ws) := by
  apply Stage.congr (ys:=payloads ws) (xs:=frame++born) _ (fun _ => now.mem_iff.symm)
  apply Stage.replace hg frame old born (stage.congr (fun _ => prior.mem_iff)) inj
    ((perm_handles tag prior).nodup_iff.mp (frame_nodup sep tag point ad.inverse))
    ((perm_handles tag now).nodup_iff.mp (frame_nodup postSep tag point nextAd.inverse))
  · intro i m
    have both : i ∈ reportHandles tag (payloads vs) ↔ i ∈ reportHandles tag (frame++old) := (perm_handles tag prior).mem_iff
    rw [handles_append] at both
    obtain ⟨p,hp',eq⟩ := frame_member (both.mpr (List.mem_append_right _ m))
    obtain ⟨v,mv,mp⟩ := mem_covered.mp hp'; exact eq ▸ (ad v mv p mp).2
  · intro r m a ma
    obtain ⟨v,mv,hit⟩ := List.mem_flatMap.mp (now.mem_iff.mpr (List.mem_append_right _ m))
    exact view_allow v tag pool (fun p mp => (nextAd v mv p mp).2) r hit a ma
  · intro r m
    obtain ⟨v,_,hit⟩ := List.mem_flatMap.mp (now.mem_iff.mpr (List.mem_append_right _ m))
    exact ⟨_,view_good v r hit⟩

theorem window_perm {h} (all : List (View h)) (cur : View h) (frame : List (View h)) (perm : all.Perm (cur::frame))
    (l r edits : List Payload) (same : cur.payloads=l++edits++r) :
    (payloads all).Perm ((payloads frame++l++r)++edits) := by
  have p := perm.flatMap_right View.payloads
  change (payloads all).Perm (cur.payloads++payloads frame) at p
  rw [same] at p
  apply p.trans (List.perm_append_comm.trans ?_)
  have swap : (edits++r).Perm (r++edits) := List.perm_append_comm
  simpa only [List.append_assoc] using (swap.append_left l).append_left (payloads frame)

theorem frame_cap {σ ops rep φ C H D j} {hs : Merger.Spec (σ:=σ) ops rep φ C} {A : Instance H D} (f : Frame hs A j) (big : 256≤j) :
    (family (f.store.views f.valid)).card≤blockCap j := by
  apply (family_count _).trans
  have size := (epoch_blocks big f.epoch.capacity).1
  rw [←f.epoch.valid.2.1.1,←List.length_flatten] at size
  change (f.epoch.head.ranks.flatten.map _).length≤blockCap j; rwa [List.length_map]

theorem erase_legal {σ ops rep φ C H D j} {hs : Merger.Spec (σ:=σ) ops rep φ C} {A : Instance H D}
    (hp : VerticalHeap V E) (point : ℕ→Point) (tag : Point→ℕ) (s : Dynamic hs A hp point tag j)
    (i : Address) (c : Cell (epochHeight j)) (lookup : s.outer.epoch.head.directory.cells i=some c)
    (alive : c.live=true) (big : 256≤j) (mon : Monotone D) (generic : PairSeparated (↑s.outer.epoch.lines : Set Point)) :
    let z := s.outer.erase i c lookup alive big mon
    SecondaryCall.LegalTrace hp point tag j s.index (z.data.calls tag) := by
  let f := s.outer
  let z := f.erase i c lookup alive big mon
  let vs := f.store.views f.valid
  let ws := z.after.store.views z.after.valid
  let pool := f.epoch.lines.image tag
  let cur := f.store.view f.valid c.slot
  let fresh := z.after.store.view z.after.valid c.slot
  obtain ⟨frame,pre,post,_,_,changes⟩ := erase_stages f i c lookup alive big mon
  change EraseWindow cur fresh z.data.patch at changes
  have cover : covered vs=f.epoch.lines := frame_covered f
  have nextCover : covered ws=f.epoch.lines.erase c.line := (frame_covered z.after).trans z.geometry
  have ad : Admits point tag pool vs := fun v mv p mp => by
    have here := cover ▸ mem_covered.mpr ⟨v,mv,mp⟩
    exact ⟨s.tickets p here,Finset.mem_image_of_mem _ here⟩
  have nextAd : Admits point tag pool ws := fun v mv p mp => by
    have here := Finset.mem_of_mem_erase (nextCover ▸ mem_covered.mpr ⟨v,mv,mp⟩)
    exact ⟨s.tickets p here,Finset.mem_image_of_mem _ here⟩
  have few := frame_cap f big
  have nextFew := frame_cap z.after big
  have sep := frame_separate f
  have postSep := frame_separate z.after
  have inj := Dynamic.ticket_inj s.tickets
  have g : PairSeparated (↑(covered vs) : Set Point) := cover ▸ generic
  change SecondaryCall.LegalTrace hp point tag j s.index (z.data.calls tag)
  cases key : z.data.patch with
  | none =>
    simp only [Removed.calls,key]
    exact ⟨discard_legal hp point tag s.index vs pool _ s.staged sep few ad.inverse,trivial⟩
  | some pat =>
    rw [key] at changes
    cases changes with
    | visible pat l r before after_ =>
      let old := patchOld pat
      let born := patchNew pat
      let outside := payloads frame++l++r
      have prev := window_perm vs cur frame pre l r old before
      have now := window_perm ws fresh frame post l r born after_
      have ready := window_legal hp point tag s.index vs ws pool s.staged (by rw [cover]; exact s.staged.scope) inj sep postSep g
        ⟨few,nextFew⟩ ad nextAd outside old born prev now
      have stage := window_stage (epoch_parameters big).1 hp point tag s.index vs ws pool s.staged inj sep postSep ad nextAd outside old born prev now
      have names : reportHandles tag old=pat.retired.flatMap (fun c => c.points.map tag) := handles_reports ..
      rw [names] at ready stage
      simp only [Removed.calls,key]
      exact ⟨ready,discard_legal hp point tag _ ws pool _ stage postSep nextFew nextAd.inverse,trivial⟩

end DCH.Parametric.Outer.Catalog
