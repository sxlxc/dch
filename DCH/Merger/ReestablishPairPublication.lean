module

public import DCH.Merger.ReestablishOwnedPieces
public import DCH.Merger.HeldPublication
public import DCH.Merger.ReestablishOuterCall
import Mathlib.Tactic

/-! Publish the repaired middle pair between its two unchanged archive
wings when both guards point outwards. Every reverse streak in the
result has its saved splitter representation. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay GuardIndex TreeSplitter
open scoped Classical
variable {S V T : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S}
local notation "Old" => SiteEnd S V G
local notation "New" => SiteEnd S T G
local notation "U" => discretize T G
local notation "D" => discretize S K

set_option maxHeartbeats 900000 in
theorem Sites.Local.publish_framed {a b p q : Old} {all : Sites table a b} (s : all.Local p q)
    {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r) (shrunk : upperClosure T⊆upperClosure V)
    (prior : ∀ j∈a::s.before.records, StableEnd v j) (later : ∀ j∈q::s.after.records, StableEnd v j) (lp : p.point.1<l.1) (rq : r.1<q.point.1)
    (model : RoofSite S T U G a.point.1 b.point.1) {x y : New} (middle : Sites table x y) (lo : x.point.1=p.point.1) (hi : y.point.1=q.point.1)
    {tab : CandidateTable V} {rows : CandidateTable T} (before : Opposite (K:=K) tab s.before.bands) (after : Opposite (K:=K) tab s.after.bands) (core : Opposite (K:=K) rows middle.bands) :
    ∃ (start stop_ : New) (front : Sites table start x) (back : Sites table y stop_)
      (repaired : Opposite (K:=K) rows (front.append (middle.append back)).bands),
      start.point=a.point ∧ stop_.point=b.point ∧ front.cuts=s.before.cuts ∧ back.cuts=s.after.cuts ∧
      ownerKey start=ownerKey a ∧ front.rowKeys=s.before.rowKeys ∧ back.rowKeys=s.after.rowKeys ∧
      front.slots=s.before.slots ∧ back.slots=s.after.slots ∧
      let next := front.append (middle.append back)
      next.energy=s.before.energy+middle.energy+s.after.energy ∧
      next.selected=(all.selected \ s.live.selected)∪middle.selected ∧ repaired.energy=before.energy+core.energy+after.energy ∧ core.ends⊆repaired.ends ∧ Published before.blocks after.blocks core.blocks repaired.blocks ∧ repaired.selections.image PointCertificate.origin=before.selections.image PointCertificate.origin∪(core.selections.image PointCertificate.origin∪after.selections.image PointCertificate.origin) := by
  let L : ReverseWing v V T l r false := ⟨edit,left,right⟩
  let R : ReverseWing v V T l r true := ⟨edit,left,right⟩
  have bm := model.restrict le_rfl (s.live.order.trans s.after.order)
  have am := model.restrict (s.before.order.trans s.live.order) le_rfl
  obtain ⟨front,revHead,hbank,hmarks,hcols,hkeys,hslots,rh,headCode,rsel⟩ := s.before.frame_both before L shrunk rows (s.before.order.trans_lt lp) lp prior bm
  obtain ⟨back,revTail,tbank,tmarks,tcols,tkeys,tslots,rt,tailCode,tsel⟩ := s.after.frame_both after R shrunk rows rq (rq.trans_le s.after.order) later am
  let a' := retype edit shrunk a (prior _ List.mem_cons_self)
  let b' := retype edit shrunk b (later _ s.after.last_record)
  let p' := retype edit shrunk p (prior _ s.before.last_record)
  let q' := retype edit shrunk q (later _ List.mem_cons_self)
  have here : x=p' := SiteEnd.column_injective (lo.trans (congrArg Prod.fst (retype_point edit shrunk p _)).symm)
  have there : y=q' := SiteEnd.column_injective (hi.trans (congrArg Prod.fst (retype_point edit shrunk q _)).symm)
  subst x y
  have shape : (front.append (middle.append back)).bands=front.bands++(middle.bands++back.bands) := by rw [Sites.append_bands,Sites.append_bands]
  let joined := revHead.append (core.append revTail)
  let result : Opposite (K:=K) rows (front.append (middle.append back)).bands := shape ▸ joined
  have full : result.energy=revHead.energy+(core.energy+revTail.energy) := by
    have castEnergy {A B : List (SiteBand S T G)} (eq : A=B) (prev : Opposite (K:=K) rows B) : (eq ▸ prev : Opposite (K:=K) rows A).energy=prev.energy := by subst B; rfl
    exact (castEnergy shape joined).trans (by simp only [joined,Opposite.append_energy])
  refine ⟨a',b',front,back,result,retype_point edit shrunk a _,retype_point edit shrunk b _,hcols,tcols,retype_ownerKey L shrunk a _,hkeys,tkeys,hslots,tslots,?_⟩
  dsimp only
  rw [Sites.append_energy,Sites.append_energy,hbank,tbank,Sites.append_selected,Sites.append_selected,hmarks,tmarks]
  refine ⟨by omega,?_,by omega,?_,?_,?_⟩
  rotate_left 1
  · have same : result.ends=joined.ends := (Opposite.transport shape.symm joined).2
    rw [same]; simp only [joined,Opposite.append_ends]; exact Finset.subset_union_left.trans Finset.subset_union_right
  · rw [Opposite.blocks_cast shape joined]
    refine ⟨revHead.blocks,revTail.blocks,?_,?_,?_⟩
    · simp only [joined,Opposite.append_blocks]
    · rwa [Opposite.block_codes,Opposite.block_codes]
    · rwa [Opposite.block_codes,Opposite.block_codes]
  · have casts {A B : List (SiteBand S T G)} (eq : A=B) (s : Opposite (K:=K) rows B) : (eq ▸ s : Opposite (K:=K) rows A).selections.image PointCertificate.origin=s.selections.image PointCertificate.origin := by subst B; rfl
    rw [casts shape joined]; simp only [joined,Opposite.append_origins,rsel,tsel]
  have cover : all.selected=s.before.selected∪(s.live.selected∪s.after.selected) :=
    (congrArg Sites.selected s.same).trans (by rw [Sites.append_selected,Sites.append_selected])
  have leftMark {z : Point} (pf : z∈s.before.selected) (inside : z∈s.live.selected) : z∈middle.selected := by
    have a := s.before.selected_column _ pf
    have b := s.live.selected_column _ inside
    exact middle.endpoint_selected.1 ((retype_selected edit shrunk p _).symm ▸ vertex_at_guard a.1 p (a.2.2.antisymm b.2.1))
  have rightMark {z : Point} (pf : z∈s.after.selected) (inside : z∈s.live.selected) : z∈middle.selected := by
    have a := s.after.selected_column _ pf
    have b := s.live.selected_column _ inside
    exact middle.endpoint_selected.2 ((retype_selected edit shrunk q _).symm ▸ vertex_at_guard a.1 q (b.2.2.antisymm a.2.1))
  rw [cover]
  ext z
  simp only [Finset.mem_union,Finset.mem_sdiff]
  specialize @leftMark z; specialize @rightMark z
  tauto

set_option maxHeartbeats 900000 in
theorem Sites.Local.publish_both {a b p q : Old} {all : Sites table a b} (s : all.Local p q)
    {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r) (shrunk : upperClosure T⊆upperClosure V)
    (prior : ∀ j∈a::s.before.records, StableEnd v j) (later : ∀ j∈q::s.after.records, StableEnd v j) (lp : p.point.1<l.1) (rq : r.1<q.point.1)
    (model : RoofSite S T U G a.point.1 b.point.1) {x y : New} (middle : Sites table x y) (lo : x.point.1=p.point.1) (hi : y.point.1=q.point.1)
    {tab : CandidateTable V} {rows : CandidateTable T} (reverse : Opposite (K:=K) tab all.bands) (core : Opposite (K:=K) rows middle.bands) :
    ∃ (start stop_ : New) (front : Sites table start x) (back : Sites table y stop_)
      (repaired : Opposite (K:=K) rows (front.append (middle.append back)).bands),
      start.point=a.point ∧ stop_.point=b.point ∧ front.cuts=s.before.cuts ∧ back.cuts=s.after.cuts ∧
      let next := front.append (middle.append back)
      next.energy=s.before.energy+middle.energy+s.after.energy ∧
      next.selected=(all.selected \ s.live.selected)∪middle.selected ∧ repaired.energy≤reverse.energy+core.energy := by
  obtain ⟨before,consumed,after,bank⟩ := s.old_reverse reverse
  obtain ⟨start,stop_,head,back,out,lo,hi,pre,post,_,_,_,_,_,energy,origins,work,_⟩ := s.publish_framed edit left right shrunk prior later lp rq model middle lo hi before after core
  exact ⟨start,stop_,head,back,out,lo,hi,pre,post,energy,origins,by omega⟩

end DCH.Merger.Historical
