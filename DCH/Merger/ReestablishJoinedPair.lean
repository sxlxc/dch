module

public import DCH.Merger.ReestablishWindowImage
public import DCH.Merger.ReestablishJoinedBand
public import DCH.Merger.SearchRankedTrace
public import DCH.Merger.ReestablishPairPublication
public import DCH.Merger.ReestablishReverseOrigins
import Mathlib.Tactic

/-! Publish the whole paired archive when Phase I returns a single
reverse streak cut at both old guards. Both original margins, their
changed selected anchors, the actual special join, and their retained
outer archives participate in the same cost bound. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay TreeSplitter GuardIndex
open scoped Classical
variable {S V T : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S} {tab : CandidateTable V}
variable {v : SpliceView} {l r : Point}
local notation "Old" => SiteEnd S V G
local notation "New" => SiteEnd S T G
local notation "D" => discretize S K
local notation "U" => discretize T G

private theorem total_paid {work middle head tail leftFee rightFee oldA oldB packet phase mark prior : ℕ}
    (charge : work+middle≤oldA+oldB+(leftFee+rightFee+packet+405+2*phase)+98+mark)
    (bank : head+(oldA+leftFee)+(rightFee+oldB)+tail≤prior) :
    work+(head+middle+tail)≤prior+packet+503+2*phase+mark := by omega

set_option maxHeartbeats 900000 in
theorem FringeInput.joined_pair {a b p q : Old} {all : Sites table a b} {s : all.Local p q} {prior : Opposite (K:=K) tab all.bands}
    (input : FringeInput s prior v l r T) (rows : CandidateTable T) (model : RoofSite S T U G a.point.1 b.point.1)
    {F : List (SiteBand S T G)} {x y : ℝ} (clean : SiteBand.Fused U p.point.1 q.point.1 F) (placed : .reversed (.cut x) (.cut y)∈F) :
    ∃ (start stop_ : New) (forward : Sites table start stop_) (reverse : Opposite (K:=K) rows forward.bands) (work : ℕ) (selected : Finset Point),
      start.point=a.point ∧ stop_.point=b.point ∧ forward.selected=all.selected\s.live.selected ∧
      forward.energy=s.before.energy+s.after.energy ∧ selected⊆reverse.selections.image PointCertificate.origin ∧
      (∀ u∈T, u∈prior.selections.image PointCertificate.origin → u∈reverse.selections.image PointCertificate.origin) ∧
      LocatedTrace v p.point q.point prior.blocks F [] reverse.blocks work s.before.spans s.after.spans ∧
      (∃ patch : ArchivePatch s forward 0,(patch.old.low.point.1<l.1 ∧ r.1<patch.old.high.point.1) ∧ ∃ u z,
        patch.window.live.bands=[SiteBand.reversed (.equality u) (.equality z)] ∧
        u.point=patch.old.low.point ∧ z.point=patch.old.high.point ∧ l.1<p.point.1 ∧ q.point.1<r.1) ∧
      ∀ (csp : ℕ), 37≤csp →
        work+reverse.energy≤prior.energy+(10+csp)*v.fresh.length+503+
          2*intervalWeight S (phaseDrop S V T all.selected forward.selected csp) p.point.1 q.point.1+
          editedClaims (S:=S) (V:=V) (T:=T) (prior.selections.image PointCertificate.origin) (reverse.selections.image PointCertificate.origin) selected csp := by
  let h := input
  obtain ⟨e,f,i,j,ol,orr,i',j',core,ex,fy,el,fr,ii,jj,im,jm,_,_,ran,cost⟩ := Sites.paid_join_at s prior h.edit h.left h.right h.low h.high h.first h.last h.oldGP h.oldDis h.gp h.dis h.cuts h.rev h.shrink h.domain h.owners h.owned h.separate h.apart h.spaced h.reverseApart h.reverseSpaced h.marks h.belongs clean placed rows
  have low : e.point.1=p.point.1 := ex.trans ((clean.ends _ placed).1 rfl)
  have high : f.point.1=q.point.1 := fy.trans ((clean.ends _ placed).2 rfl)
  obtain ⟨layout⟩ := h.join_layout (el.1.trans_eq low) (high.symm.trans_lt fr.2)
  let w := layout.expanded
  let L := layout.left
  let R := layout.right
  let wl : ReverseWing v V T l r false := ⟨h.edit,h.left,h.right⟩
  let wr : ReverseWing v V T l r true := ⟨h.edit,h.left,h.right⟩
  have ei : e=L.hi := SiteEnd.equality.inj (SiteEnd.column_injective (a₁:=.equality e) (a₂:=.equality L.hi) (low.trans ((congrArg (fun z : Old => z.point.1) layout.beginEq).trans (congrArg Prod.fst L.stop).symm)))
  have fj : f=R.lo := SiteEnd.equality.inj (SiteEnd.column_injective (a₁:=.equality f) (a₂:=.equality R.lo) (high.trans ((congrArg (fun z : Old => z.point.1) layout.endEq).trans (congrArg Prod.fst R.start).symm)))
  subst e f
  have gp := Finset.union_comm S T ▸ h.gp
  obtain ⟨A,left,oneL,shortL,Acredits,Aorig⟩ := wl.left_margin L.start L.stop layout.leftInside el.2 L.cells i i' ii.symm ol rows h.oldGP h.oldDis gp h.dis.symm h.cuts h.rev L.negative h.shrink layout.leftOwned im h.reverseApart h.reverseSpaced
  obtain ⟨B,right,oneR,shortR,Bcredits,Borig⟩ := wr.right_margin R.start R.stop layout.rightInside fr.1 R.cells j j' jj.symm orr rows h.oldGP h.oldDis gp h.dis.symm h.cuts h.rev R.negative h.shrink layout.rightOwned jm h.reverseApart h.reverseSpaced
  have cuts (k : Shortcut) (m : k∈K) := (h.rev k m).shrink h.shrink (Subset.rfl : upperClosure S⊆_)
  have streak := model_between gp h.dis.symm cuts i'.rays.vertex.1 j'.rays.vertex.1 (selected_span i') (selected_span j')
  let base (forward _new : Finset Point) (csp : ℕ) := ol.cell.energy+orr.cell.energy+(10+csp)*v.fresh.length+405+
    2*intervalWeight S (phaseDrop S V T all.selected forward csp) p.point.1 q.point.1
  obtain ⟨out,formed,keptSides,spent,charge⟩ := stitch_joined A B left right ii.symm jj.symm core streak (OpenBoundary.windowReads ol+OpenBoundary.windowReads orr) base cost
  obtain ⟨u,z,middle,us,zs,shape,bank,sel⟩ := layout.band h model clean placed
  let one : Opposite (K:=K) rows [SiteBand.reversed (.equality u) (.equality z)] := .reverse u z (wl.crossing L.lo layout.leftInside.1) (wr.crossing R.hi layout.rightInside.2) (L.start.trans us.symm) (R.stop.trans zs.symm) out.ready .done
  let piece : Opposite (K:=K) rows middle.bands := shape ▸ one
  have zero := Opposite.transport shape.symm one
  have en : piece.energy=out.ready.energy := zero.1.trans (Nat.add_zero _)
  have inc : out.ready.ends⊆piece.ends := by rw [zero.2]; intro z m; simp [one,Opposite.ends,m]
  have xco : u.point.1=w.low.point.1 := (congrArg Prod.fst us).trans (congrArg (fun z : Old => z.point.1) layout.start).symm
  have yco : z.point.1=w.high.point.1 := (congrArg Prod.fst zs).trans (congrArg (fun z : Old => z.point.1) layout.stop).symm
  have before : w.low.point.1<l.1 := (congrArg (fun z : Old => z.point.1) layout.start).trans_lt ((congrArg Prod.fst L.start).symm.trans_lt layout.leftInside.1)
  have after : r.1<w.high.point.1 := (layout.rightInside.2.trans_eq (congrArg Prod.fst R.stop)).trans_eq (congrArg (fun z : Old => z.point.1) layout.stop).symm
  have lb : w.low.toRight.1≤l.1 := (congrArg (fun z : Old => z.toRight.1) layout.start).trans_le ((congrArg Prod.fst L.start).symm.trans_lt layout.leftInside.1).le
  have rb : r.1≤w.high.toLeft.1 := (layout.rightInside.2.trans_eq (congrArg Prod.fst R.stop)).le.trans_eq (congrArg (fun z : Old => z.toLeft.1) layout.stop).symm
  have insideR := high.symm.trans_lt fr.2
  have gap := el.2.trans fr.1
  obtain ⟨fl,fr⟩ := w.localPart.stable_wings h.edit h.left h.right h.oldGP h.oldDis h.apart
  obtain ⟨start,stop_,front,back,rev,a',b',_,_,initial,frontKeys,backKeys,frontSlots,backSlots,phase,marked,paid,sub,within,globalNames⟩ := w.localPart.publish_framed h.edit h.left h.right h.shrink (fl lb) (fr rb) before after model middle xco yco layout.head layout.tail piece
  let forward := front.append (middle.append back)
  have holds := rev.retains_cells out.ready (inc.trans sub)
  refine ⟨start,stop_,forward,rev,out.work,out.selected,a',b',?_,?_,out.kept.trans holds,?_,?_,?_,?_⟩
  · simpa only [w.selected,sel,Finset.union_empty] using marked
  · simpa only [w.energies.1,w.energies.2,bank,Nat.add_zero] using phase
  · intro u present mem
    obtain ⟨c,cm,rfl⟩ := Finset.mem_image.mp mem
    rcases layout.covers c cm with front|left|right|back|within
    · exact globalNames ▸ Finset.mem_union_left _ front
    · exact holds (keptSides (Finset.mem_union_left _ (Aorig ▸ left)))
    · exact holds (keptSides (Finset.mem_union_right _ (Borig ▸ right)))
    · exact globalNames ▸ Finset.mem_union_right _ (Finset.mem_union_right _ back)
    · exact (SpliceView.Valid.old_middle_absent h.edit h.left h.right c.rays.vertex within present).elim
  · have oneRun : ReadDouble v G L.block R.block one.blocks out.work := by
      change ReadDouble v G L.block R.block [⟨wl.crossing L.lo layout.leftInside.1,wr.crossing R.hi layout.rightInside.2,out.ready⟩] out.work
      rw [formed,spent]
      exact read_double L R A B ol orr oneL oneR ii jj rfl rfl shortL shortR left right core ran gap streak
    have boundary : SiteBand.reversed (.cut p.point.1) (.cut q.point.1)∈F := by
      rw [←(clean.ends _ placed).1 rfl,←(clean.ends _ placed).2 rfl]
      exact placed
    have lkey : L.block.b.point=p.point := L.stop.trans (congrArg SiteEnd.point layout.beginEq).symm
    have rkey : R.block.a.point=q.point := R.start.trans (congrArg SiteEnd.point layout.endEq).symm
    have done := MiddleTrace.joined (inward_left h.left (el.1.trans_eq low)) (inward_right h.right insideR)
      layout.stored.1 layout.stored.2 lkey rkey boundary oneRun
    have cut : Detached v p.point q.point prior.blocks layout.head.blocks layout.tail.blocks := by
      obtain ⟨mid,old⟩ := layout.segment
      refine ⟨(L.block::mid)++[R.block],?_,fun _ => ⟨L.block,rfl,lkey⟩,fun _ => ⟨R.block,List.getLast?_concat,rkey⟩⟩
      rw [old]
      simp only [List.append_assoc,List.nil_append,List.cons_append]
      rfl
    refine done.locate cut ?_ (w.positions layout.head layout.tail h.left h.right before after
      (.inr (el.1.trans_eq low)) (.inr insideR))
    rwa [Opposite.blocks_cast shape one] at within
  · refine ⟨⟨w,_,_,⟨front,middle,back,rfl⟩,xco,yco,
      stable_owner_of_column h.edit h.shrink _ (fl lb _ w.front.last_record) _ xco,
      stable_owner_of_column h.edit h.shrink _ (fr rb _ List.mem_cons_self) _ yco,initial,frontKeys,backKeys,frontSlots,backSlots,?_⟩,⟨before,after⟩,u,z,shape,
      us.trans (congrArg SiteEnd.point layout.start).symm,
      zs.trans (congrArg SiteEnd.point layout.stop).symm,
      el.1.trans_eq low,insideR⟩
    change middle.records.length≤2
    rw [middle.records_bands,shape]
    exact Nat.le_succ 1
  · intro csp large
    have expense := charge forward.selected (rev.selections.image PointCertificate.origin) csp holds large
    rw [en] at paid
    have oldBank := layout.energy
    dsimp only [L] at Acredits
    dsimp only [R] at Bcredits
    rw [Acredits,Bcredits] at oldBank
    rw [paid]
    exact total_paid expense oldBank

end DCH.Merger.Historical
