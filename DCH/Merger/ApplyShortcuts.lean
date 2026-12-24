module

public import DCH.Merger.SpliceClipArray
public import DCH.Merger.GapCut
import Mathlib.Tactic

/-! The shortcut repaired by a legal replacement is found at the removed
vertex. Its two neighbors and the new vertices decide whether it survives,
even when other inputs lie arbitrarily far outside the edited window. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.SpliceView
open Set Overlay
open scoped Classical

theorem above_intermediate {T : Finset Point} (k : Shortcut) {a b p : Point}
    (ap : a.1<p.1) (pb : p.1<b.1) (pa : a∈upperClosure T) (bb : b∈upperClosure T) (vert : p∈upperVertices T)
    (left : k.height a.1≤a.2) (right : k.height b.1≤b.2) : k.height p.1<p.2 := by
  rw [k.height_as_affine] at left right ⊢
  exact (edgeHeight_ge_in_slab (ap.trans pb) left right ⟨ap.le,pb.le⟩).trans_lt
    (upperVertex_strictly_above_chord vert pa bb ap pb)

/-- A surviving witness outside the replacement has an old neighbor between
it and the removed vertex. That neighbor is itself a witness in the patch. -/
theorem Valid.effective_patch {T U : Finset Point} {v : SpliceView} (edit : v.Valid T U) (k : Shortcut)
    (center : k.height v.old.1<v.old.2) : k.effective U ↔ ∃ p∈v.patch,k.height p.1<p.2 := by
  have old := edit.before.increasing
  change (v.prefixPart++v.leftEnd.toList++[v.old]++v.rightEnd.toList++v.suffixPart).Pairwise _ at old
  have sorted := old
  obtain ⟨mid,_,toEnd⟩ := List.pairwise_append.mp sorted
  obtain ⟨pre,_,toRight⟩ := List.pairwise_append.mp mid
  obtain ⟨first,_,toOld⟩ := List.pairwise_append.mp pre
  obtain ⟨_,_,toLeft⟩ := List.pairwise_append.mp first
  have new_ := edit.new_patch
  constructor
  · rintro ⟨p,vert,active⟩
    have pm := mem_upperChain.mpr vert
    rw [new_] at pm
    rcases List.mem_append.mp pm with pp|right
    · rcases List.mem_append.mp pp with left|inside
      · cases side : v.leftEnd with
        | none => simp [edit.left side] at left
        | some l =>
          have lmem : l∈v.leftEnd.toList := by simp [side]
          have pv := (edit.before.vertices p).mp (by simp [oldList,left])
          exact ⟨l,by simp [patch,side],above_intermediate k (toLeft p left l lmem)
            (toOld l (List.mem_append_right _ lmem) _ List.mem_cons_self) pv.1 edit.old_vertex.1 (edit.old_left_link side).1 active.le center.le⟩
      · exact ⟨p,inside,active⟩
    · cases side : v.rightEnd with
      | none => simp [edit.right side] at right
      | some r =>
        have rmem : r∈v.rightEnd.toList := by simp [side]
        have pv := (edit.before.vertices p).mp (by simp [oldList,right])
        exact ⟨r,by simp [patch,side],above_intermediate k
          (toRight v.old (List.mem_append_right _ List.mem_cons_self) r rmem)
          (toEnd r (List.mem_append_right _ rmem) p right) edit.old_vertex.1 pv.1 (edit.old_right_link side).2.1 center.le active.le⟩
  · rintro ⟨p,hp,high⟩
    exact ⟨p,mem_upperChain.mp (new_ ▸ List.mem_append_left _ (List.mem_append_right _ hp)),high⟩

/-- A local release instruction for the shortcut handle, or none. -/
def AnchorOwners.retire {v : SpliceView} (a : AnchorOwners v) : Option Shortcut :=
  a.center.filter fun k => !(v.patch.any fun p => decide (k.height p.1<p.2))

def retain (H : Finset Shortcut) (discard : Option Shortcut) : Finset Shortcut :=
  match discard with | none => H | some h => H.erase h

theorem mem_retain {H : Finset Shortcut} {o : Option Shortcut} {k} :
    k∈retain H o ↔ k∈H ∧ o≠some k := by cases o <;> simp [retain,and_comm,ne_comm]

theorem AnchorOwners.retire_iff {T U : Finset Point} {v : SpliceView} {H : Finset Shortcut} (a : AnchorOwners v)
    (edit : v.Valid T U) (stored : a.Correct H) (active : ∀ k∈H,k.effective T) (k : Shortcut) :
    a.retire=some k ↔ k∈H ∧ ¬k.effective U := by
  have cent := stored.2.1 k
  change a.center=some k ↔ _ at cent
  have stays (p : Point) (hm : p∈v.oldList) (ne : p≠v.old) : p∈v.newList := by
    simp only [oldList,List.mem_append,List.mem_singleton] at hm
    simp only [newList,List.mem_append];tauto
  constructor
  · intro gone
    obtain ⟨saved,absent⟩ := Option.filter_eq_some_iff.mp gone
    obtain ⟨member,high⟩ := cent.mp saved
    refine ⟨member,fun eff => ?_⟩
    obtain ⟨p,hp,lt⟩ := (edit.effective_patch k high).mp eff
    have present : v.patch.any (fun p => decide (k.height p.1<p.2))=true :=
      List.any_eq_true.mpr ⟨p,hp,decide_eq_true lt⟩
    simp [present] at absent
  · rintro ⟨member,expired⟩
    obtain ⟨p,vert,above⟩ := active _ member
    have eq : p=v.old := by
      by_contra neq
      exact expired ⟨p,(edit.after.vertices p).mp (stays p ((edit.before.vertices p).mpr vert) neq),above⟩
    subst p
    apply Option.filter_eq_some_iff.mpr
    refine ⟨cent.mpr ⟨member,above⟩,?_⟩
    simpa using (not_exists.mp ((edit.effective_patch k above).not.mp expired))

theorem AnchorOwners.active_after {T U : Finset Point} {v : SpliceView} {H : Finset Shortcut} (a : AnchorOwners v)
    (edit : v.Valid T U) (stored : a.Correct H) (active : ∀ k∈H,k.effective T) (k : Shortcut) :
    k∈retain H a.retire ↔ k∈H ∧ k.effective U := by
  rw [mem_retain];have iff_ := a.retire_iff edit stored active k;tauto

theorem closure_below_inactive {T : Finset Point} {k : Shortcut} (none : ¬k.effective T) :
    upperClosure T⊆k.halfplane := by
  rw [←upperClosure_upperVertices T]
  have vertices : upperVertices T⊆k.halfplane := fun p vert => le_of_not_gt (fun high => none ⟨p,vert,high⟩)
  have hull := convexHull_min vertices k.convex_halfplane
  rintro ⟨x,y⟩ ⟨z,above,mem⟩
  exact above.trans (hull mem)

theorem clearance_after {B : Finset Point} {H K : Finset Shortcut}
    (active : ∀k,k∈K ↔ k∈H ∧ k.effective B) : clippedRegion (upperClosure B) K=clippedRegion (upperClosure B) H := by
  ext p;rw [mem_clippedRegion,mem_clippedRegion]
  constructor
  · rintro ⟨inside,cuts⟩;refine ⟨inside,fun k hk => ?_⟩
    by_cases e : k.effective B
    · exact cuts k ((active _).mpr ⟨hk,e⟩)
    · exact closure_below_inactive e inside
  · rintro ⟨inside,cuts⟩;exact ⟨inside,fun k hk => cuts k ((active _).mp hk).1⟩

end DCH.Merger.SpliceView
