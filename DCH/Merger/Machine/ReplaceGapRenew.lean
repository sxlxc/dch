module

public import DCH.Merger.Machine.ReplaceGapRooms
public import DCH.Merger.Machine.SeparatedArchive

/-! Rebuild the reusable incident-edge invariant from the actual returned
heap. Only the two slots on the new gap can be occupied. If the search
skipped a surviving gap, its original facing and contact records still
certify the edited geometry. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch Overlay
open scoped Classical

variable {was h : Storage} {t : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {dir l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L dir l r A B es xs slots} {prior : Point→Bool→ℕ}
  {e : Point×Point} {side : Bool} {out inc : Data}
local notation "J" => I.replace d p L
local notation "coords" => List.map Cell.point (post.chain false++post.chain true)
local notation "raw" => pairData e out inc p

theorem GapReturn.renew_archive (ret : GapReturn post raw prior h)
    (rows : GapRows I (fun g => cells g A B) e side out inc) (pt : ∀g,(cells g A B).map Cell.point=I.side g)
    (ok : I.Legal) (oldGP : GeneralPosition I.points) (oldEx : exclusive I) (gap : gapPartner I e)
    (legal : LegalReplace I d p L) (gone : p∉(J).points) (gp : GeneralPosition (J).points) (ex : exclusive J)
    (stored : (rows.atlas pt ok oldGP oldEx gap).Stored was (locate es) prior) :
    SeparatedArchive (J) post.chain h post.loc ret.room := by
  have pts (g) : (post.chain g).map Cell.point=(J).side g := (ret.entry.scene.points g).trans (legal.result.side_canonical g).symm
  obtain ⟨ports,backs,_⟩ := ret.resident legal gone
  have blank {q} (mq : q∈coords) (f : Bool)
      (off : ∀edge,gapPartner (J) edge → q≠(if f then edge.1 else edge.2)) : read h (ret.room q f) 0=some .nil :=
    (ret.raw_room legal gone mq f 0).trans (ret.entry.searched_blank ret.gap mq f off
      (ret.entry.other_marks rows pt ok oldGP oldEx gap legal gp ex stored ret.marks mq f off))
  have copied {q} (mq : q∈coords) (f) (a : Data) (stored_ : (a.atRow (ret.room q f)).Stored ret.searched) :
      (a.atRow (ret.room q f)).Stored h := ⟨(ret.raw_room legal gone mq f 0).trans stored_.edit,
    (ret.raw_room legal gone mq f 1).trans stored_.keep,(ret.raw_room legal gone mq f 2).trans stored_.target⟩
  have filled {edge : Point×Point} (present : gapPartner (J) edge) {g : Bool} {o i : Data} (r : GapRows (J) post.chain edge g o i)
      (l : (o.atRow (ret.room edge.1 true)).Stored ret.searched) (rr : (i.atRow (ret.room edge.2 false)).Stored ret.searched) :
      SeparatedArchive (J) post.chain h post.loc ret.room := by
    have off (b) (c) (mc : c∈post.chain b) (f : Bool) (ne : c.point≠if f then edge.1 else edge.2) :=
      blank (post.coord_mem mc) f (fun a g => (gap_partner_unique g present) ▸ ne)
    exact .pair present r (r.stored pts legal.result gp ex present ports backs off
      (copied (post.coord_of_vertex present.1.1) true o l) (copied (post.coord_of_vertex present.1.2.1) false i rr)).slots
  by_cases any : ∃e',gapPartner (J) e'
  · obtain ⟨edge,present⟩ := any
    obtain ⟨_,g,a,b,atA,atB,_,effect⟩ := ret.gap.2.2 edge present
    by_cases active : ret.job.isSome
    · simp only [active,true_or,ite_true] at effect
      obtain ⟨x,mx,y,my,px,py,lo,hi,lr,rr⟩ := effect.resident (fun no => Bool.noConfusion no)
      refine filled present (g:=g) (o:=⟨a,b,y⟩) (i:=⟨b,a,x⟩) ?_ lr rr
      exact ⟨py,px,lo,hi,⟨List.mem_of_getLast? atA,List.mem_of_head? atB,my⟩,⟨List.mem_of_head? atB,List.mem_of_getLast? atA,mx⟩⟩
    · have idle : ret.job.isSome=false := Bool.eq_false_iff.mpr active
      have same : ret.searched=resetGuard ret.prepared.heap post.loc post.guards.right ∧ gapPartner I edge := by
        simpa [BridgeEntry.gapContext,idle] using effect
      have id : edge=e := gap_partner_unique same.2 gap
      subst edge
      have survives {q} (m : q∈upperVertices (J).points) : q≠p := fun eq => gone ((congrArg (fun a => a∈(J).points) eq).mp (upperVertices_subset _ m))
      have none_ := pair_untouched (out:=out) (inc:=inc) (survives present.1.1).symm (survives present.1.2.1).symm prior
      have prev (q) (mq : q∈(A++B).map Cell.point) (f) (a : Data) (st : (a.atRow (prior q f)).Stored was) :
          (a.atRow (ret.room q f)).Stored ret.searched := by
        have rd (j : Fin 9) (nj : j≠5) : read ret.searched (ret.room q f) j=read ret.prepared.heap (ret.room q f) j :=
          same.1 ▸ Edit.read_same _ _ _ _ (.inr nj)
        have mark := ret.marks q mq f
        rw [none_] at mark
        have sameRow := ret.entry.carried q mq
        exact ⟨(rd 0 (by decide)).trans (by simpa only [sameRow] using mark.trans st.edit),
          (rd 1 (by decide)).trans (ret.entry.readRoom q mq f 1 (by decide) _ st.keep),
          (rd 2 (by decide)).trans (ret.entry.readRoom q mq f 2 (by decide) _ st.target)⟩
      have lp : e.1∈(A++B).map Cell.point := rows.right ▸ List.mem_map_of_mem (f:=Cell.point) (Retained.side_in rows.incomingCells.2.2)
      have rp : e.2∈(A++B).map Cell.point := rows.left ▸ List.mem_map_of_mem (f:=Cell.point) (Retained.side_in rows.outgoingCells.2.2)
      have a0 := (atlas_slots_at _ stored lp).used true out (by change pairData e out inc e.1 true=some out;simp [pairData])
      have b0 := (atlas_slots_at _ stored rp).used false inc (by change pairData e out inc e.2 false=some inc;simp [pairData])
      exact filled present (post.persist_gap rows pt legal gone ex gap present) (prev _ lp true out a0) (prev _ rp false inc b0)
  · refine .empty (fun l r m => any ⟨(l,r),gap_old_or_event legal.result gp ex m.1 m.2 (old_gap_excludes_events legal gp ex gap)⟩) ?_
    intro b c m
    let owner := ports b c m
    exact ⟨owner.first,owner.second,fun f _ => blank (post.coord_mem m) f (fun e g => (any ⟨e,g⟩).elim),fun _ _ no => by contradiction⟩

end DCH.Merger.Physical.PaperReplace
