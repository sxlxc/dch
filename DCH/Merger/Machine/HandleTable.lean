module

public import DCH.Merger.Machine.HandleBuild
public import DCH.Merger.Machine.HullRefresh
import Mathlib.Tactic

/-! Translate the constructed joint address table into the stable-row
interface used by geometric publication. Report locators reach exactly
one coordinate and every caller occurrence remains available. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.Alignment
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice

def locate (es : List Item) (p : Point) :=
  ((es.find? fun e => decide (e.group.primary.point=p)).map Item.addr).getD 0

theorem locate_mem {es : List Item} (nd : (es.map (fun e => e.group.primary.point)).Nodup) {e : Item} (he : e∈es) :
    locate es e.group.primary.point=e.addr := by
  induction es with
  | nil => simp at he
  | cons f fs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp he with rfl|h
    · simp [locate]
    · have ne : f.group.primary.point≠e.group.primary.point := fun eq => fresh (List.mem_map.mpr ⟨e,h,eq.symm⟩)
      simpa [locate,List.find?,ne] using ih tail h

theorem Outcome.member {m n xs ys dir es} (out : Outcome m n xs ys dir es) {q : Cell} (hq : q∈xs++ys) :
    ∃ e∈es, ∃ d, e.group.owners.atSide d=some q ∧ q.point=e.group.primary.point ∧ locate es q.point=e.addr := by
  have get_ {d : Bool} {e : Item} (he : e∈es) (side_ : e.group.owners.atSide d=some q) :
      e.group.owners.atSide d=some q ∧ q.point=e.group.primary.point ∧ locate es q.point=e.addr := by
    have eq := ((out.ok e he).1.rows d q side_).1
    exact ⟨side_,eq,eq ▸ locate_mem out.points he⟩
  rcases List.mem_append.mp hq with hx|hy
  · rw [←out.left] at hx
    obtain ⟨e,he,eq⟩ := List.mem_filterMap.mp hx
    exact ⟨e,he,false,get_ (d:=false) he eq⟩
  · rw [←out.right] at hy
    obtain ⟨e,he,eq⟩ := List.mem_filterMap.mp hy
    exact ⟨e,he,true,get_ (d:=true) he eq⟩

theorem Outcome.stable {m n xs ys dir es} (out : Outcome m n xs ys dir es) (cx : Chain m.heap 1 xs) (cy : Chain m.heap 1 ys) :
    HullRefresh.StableRows n.heap dir [] (locate es) (xs++ys) := by
  refine ⟨?_,?_,?_⟩
  · intro r hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    obtain ⟨e,he,d,oc,_,eq⟩ := out.member hq
    obtain ⟨_,back,parent,mark⟩ := out.ok e he
    simpa [VisibleFlags.row,VisibleFlags.word,eq] using And.intro (back d q oc) (And.intro parent mark)
  · intro a ha ho
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha
    obtain ⟨e,he,_,_,_,eq⟩ := out.member hq
    rw [eq,List.map_append] at ho
    exact out.fresh _ he ((List.mem_append.mp ho).elim (cx.live e.addr) (cy.live e.addr))
  · intro q hq p hp same
    obtain ⟨e,he,_,_,qe,le⟩ := out.member hq
    obtain ⟨f,hf,_,_,pf,lf⟩ := out.member hp
    have id := List.inj_on_of_nodup_map out.handles he hf (le.symm.trans (same.trans lf))
    exact qe.trans (id ▸ pf.symm)

end DCH.Merger.Physical.SharedHandle.Alignment
