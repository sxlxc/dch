module

public import DCH.Merger.Machine.ReplaceGapRenew
public import DCH.Merger.Machine.CreateGapProgram

/-! A separated pair stays separated when either upper closure shrinks.
The archive created on that pair supplies the old slots, including the
case where removing the last point from a side has left every slot empty. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch Overlay
open scoped Classical

variable {I : Inputs} {d g : Bool} {p : Point} {L : List Point}
local notation "J" => I.replace d p L

theorem shrink_separated (legal : LegalReplace I d p L) (split : Separated (I.side g).toFinset (I.side (!g)).toFinset) :
    Separated ((J).side g).toFinset ((J).side (!g)).toFinset := by
  have shrink (b : Bool) : upperClosure ((J).side b).toFinset⊆upperClosure (I.side b).toFinset := by
    by_cases eq : b=d
    · exact eq ▸ legal.shrinking
    · have opp : b=(!d) := by cases b <;> cases d <;> simp_all
      rw [opp,fixedSide]
  intro a ma b mb
  obtain ⟨x,mx,hi⟩ := (closure_iff_roof.mp (shrink g (subset_upperClosure _ ma))).1.2
  obtain ⟨y,my,lo⟩ := (closure_iff_roof.mp (shrink (!g) (subset_upperClosure _ mb))).1.1
  exact lt_of_le_of_lt hi ((split x (upperVertices_subset _ (mem_upperChain.mp mx)) y (upperVertices_subset _ (mem_upperChain.mp my))).trans_le lo)

theorem single_no_events (ok : I.Legal) (gp : GeneralPosition I.points) (ex : exclusive I) (empty : I.side g=[]) : I.eventSet=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z m
  have pair := (events_cover gp ex z.point).mp ⟨z,((eventSet_spec ok gp ex).1 z).mp m,rfl⟩
  have on_ : z.point∈upperHull (I.side g).toFinset := by cases g;exact pair.1;exact pair.2
  have cover := (isClosed_upperClosure (I.side g).toFinset).closure_eq ▸ on_.1
  obtain ⟨a,ma,_⟩ := (closure_iff_roof.mp cover).1.2
  have mem := upperVertices_subset _ (mem_upperChain.mp ma)
  rw [empty] at mem
  exact (Finset.notMem_empty a) mem

variable {was h : Storage} {t : Mem} {dir l r : ℕ} {A B : List Cell} {es : List Item} {xs : List Cell}
  {slots : Bool→Point→Bool→Option ℕ} {post : SplicePost was t I d p L dir l r A B es xs slots} {prior : Point→Bool→ℕ}

theorem GapReturn.empty_archive (ret : GapReturn post (fun _=>none) prior h)
    (legal : LegalReplace I d p L) (gone : p∉(J).points) (empty : I.side (!d)=[])
    (blank : ∀b,∀c∈cells b A B,Slots was (locate es c.point) (prior c.point) (fun _=>none)) :
    SeparatedArchive (J) post.chain h post.loc ret.room := by
  have noMix := noMixed_of_empty ((fixedSide I d p L).trans empty)
  obtain ⟨ports,_,_⟩ := ret.resident legal gone
  refine .empty noMix ?_
  intro b c m
  let room := ports b c m
  refine ⟨room.first,room.second,?_,fun _ _ no => by contradiction⟩
  intro f _
  have coord := post.coord_mem m
  apply (ret.raw_room legal gone coord f 0).trans
  apply ret.entry.searched_blank ret.gap coord f (fun e ge => (noMix _ _ ⟨ge.1,ge.2.1⟩).elim)
  by_cases old : c.point∈(A++B).map Cell.point
  · obtain ⟨z,mz,pt⟩ := List.mem_map.mp old
    have nil_ : read was (prior c.point f) 0=some .nil := by
      obtain ⟨b,mb⟩ : ∃b,z∈cells b A B := (List.mem_append.mp mz).elim (fun m => ⟨false,m⟩) (fun m => ⟨true,m⟩)
      exact pt ▸ (blank b z mb).empty f rfl
    rw [ret.marks _ old f];split <;> first | rfl | exact nil_
  · exact (ret.entry.newRooms _ coord old).1 f

/-- The previous archive determines the complete replacement input. No
post-splice incidence data are supplied by the caller. -/
theorem initial_archive {regs : Fin 10→Word} (old : Ready ⟨regs,was⟩ I dir l r A B es)
    {loc : Point→ℕ} (agree : ∀q∈(A++B).map Cell.point,locate es q=loc q)
    (archive : SeparatedArchive I (fun b => cells b A B) was loc prior)
    (legal : LegalReplace I d p L) (gone : p∉(J).points) (oldGP : GeneralPosition I.points) (newGP : GeneralPosition (J).points)
    (split : Separated (I.side g).toFinset (I.side (!g)).toFinset) :
    I.eventSet=∅ ∧ (J).eventSet=∅ ∧ ∃atlas : Atlas I (fun b => cells b A B),
      atlas.Stored was (locate es) prior ∧ ∀{xs t slots} (post : SplicePost was t I d p L dir l r A B es xs slots) {h}
        (ret : GapReturn post (atlas.data p) prior h),SeparatedArchive (J) post.chain h post.loc ret.room := by
  have before := GapCreate.split_exclusive split
  have after_ := GapCreate.split_exclusive (shrink_separated legal split)
  have back (b) (c) (m : c∈cells b A B) : read was c.addr 2=some (.ptr (locate es c.point)) :=
    GapCreate.back_of_ready old (fun _ _ => rfl) m
  cases archive with
  | @pair e side out inc gap rows data =>
    let atlas := rows.atlas old.side_points old.legal oldGP before gap
    have stored : atlas.Stored was (locate es) prior := ⟨fun b c m => agree c.point (List.mem_map_of_mem (Retained.side_in m)) ▸ data b c m,back⟩
    exact ⟨gap_no_events old.legal oldGP before gap,old_gap_excludes_events legal newGP after_ gap,atlas,stored,
      fun {_ _ _} _ {_} ret => ret.renew_archive rows old.side_points old.legal oldGP before gap legal gone newGP after_ stored⟩
  | empty none_ data =>
    have empty : I.side (!d)=[] := by
      by_contra ne
      have occ (b : Bool) : (I.side b).toFinset.Nonempty := by
        by_cases same : b=d
        · exact same ▸ ⟨p,List.mem_toFinset.mpr legal.present⟩
        · have opp : b=(!d) := by cases b <;> cases d <;> simp_all
          obtain ⟨q,mq⟩ := List.exists_mem_of_ne_nil _ ne
          exact opp ▸ ⟨q,List.mem_toFinset.mpr mq⟩
      obtain ⟨ends⟩ := GapCreate.ends_of_domains I _ g old.legal old.side_points (occ g) (occ (!g)) split
      exact none_ _ _ ⟨ends.gap.1,ends.gap.2.1⟩
    have blank := fun b c (m : c∈cells b A B) => (agree c.point (List.mem_map_of_mem (Retained.side_in m))).symm ▸ data b c m
    exact ⟨single_no_events old.legal oldGP before empty,single_no_events legal.result newGP after_ ((fixedSide I d p L).trans empty),
      emptyAtlas _ none_,emptyAtlas_stored blank back,fun {_ _ _} _ {_} ret => ret.empty_archive legal gone empty blank⟩

end DCH.Merger.Physical.PaperReplace
