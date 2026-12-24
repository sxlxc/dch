module

public import DCH.Merger.Machine.RetainedCover
import Mathlib.Tactic

/-! The new caller base belongs to the indicated source. All untouched
source bases and every surviving preferred representative remain fixed. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.Retained
open PointerMachine FingerTree.Code SourceSplice Alignment Register Creation
open scoped Classical

theorem side_unique {A B : List Cell} {d t : Bool} {z : Cell} (nd : (addresses A B).Nodup)
    (hz : z∈cells t A B) (old : z∈cells d A B) : t=d := by
  have cross := (List.nodup_append.mp (List.map_append ▸ (show ((A++B).map Cell.addr).Nodup from nd))).2.2
  cases t <;> cases d <;> try rfl
  · exact False.elim (cross _ (List.mem_map_of_mem (f:=Cell.addr) hz) _ (List.mem_map_of_mem (f:=Cell.addr) old) rfl)
  · exact False.elim (cross _ (List.mem_map_of_mem (f:=Cell.addr) old) _ (List.mem_map_of_mem (f:=Cell.addr) hz) rfl)

theorem visible_owned (I : Inputs) {p : Point} (hp : p∈I.visible) : ∃ t, p∈I.side t := by
  have mem := upperVertices_subset _ (mem_upperChain.mp hp)
  change p∈I.left.toFinset∪I.right.toFinset at mem
  exact (Finset.mem_union.mp mem).elim (fun h => ⟨false,List.mem_toFinset.mp h⟩) (fun h => ⟨true,List.mem_toFinset.mp h⟩)

variable {s m n : Memory} {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item} {d : Bool} {old x : Cell} {b : ℕ} {c : Cell}
variable (st : Done s m n I dir l r A B es d old x b c)
include st

theorem Done.bases {fs : List Item} (post : Ready n I dir l r (A.map (change old x)) (B.map (change old x)) fs) :
    (basesOf A B).update (basesOf (A.map (change old x)) (B.map (change old x))) I d old.point [(x.point,x.base)] := by
  let tr := change old x
  have inNew (t : Bool) (z : Cell) (hz : z∈cells t A B) : tr z∈cells t (A.map tr) (B.map tr) := by
    rw [side_changed];exact List.mem_map_of_mem hz
  constructor
  · intro t q hq keep
    obtain ⟨v,hv,rfl⟩ := st.ready.find hq
    have ne : v.addr≠old.addr := by
      intro eq
      obtain rfl : v=old := List.inj_on_of_nodup_map st.ready.shells (side_in (d:=t) hv) (side_in st.mem) eq
      exact keep.elim (fun diff => diff (side_unique st.ready.shells hv st.mem)) (fun diff => diff rfl)
    have newId := post.base_id (inNew t v hv)
    rw [show (tr v).point=v.point from change_point ..,show (tr v).base=v.base by simp [tr,change,ne]] at newId
    exact newId.trans (st.ready.base_id hv).symm
  · intro q id h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
    simpa [tr,change,Rebase.withBase,st.same] using post.base_id (inNew d old st.mem)

theorem Done.preserves {p : Point} (vis : p∈I.visible) {a : ℕ}
    (was : FingerTree.Code.read s.heap (locate es p) 0=some (.ptr a))
    (owns : (basesOf (A.map (change old x)) (B.map (change old x))).owns I p a)
    {fs : List Item} (post : Ready n I dir l r (A.map (change old x)) (B.map (change old x)) fs) :
    FingerTree.Code.read n.heap (locate es p) 0=some (.ptr a) := by
  obtain ⟨t,mem⟩ := visible_owned I vis
  obtain ⟨z,hz,rfl⟩ := st.ready.find mem
  have hp := List.mem_map_of_mem (f:=Cell.point) (side_in (d:=t) hz)
  by_cases e : z.point=old.point
  · rw [e] at was owns ⊢
    have fromOld := (Extends.read st.oldHeap was).symm.trans st.former.primary
    have oldId : a=b := Word.ptr.inj (Option.some.inj fromOld)
    subst a
    obtain ⟨u,mem,id⟩ := owns
    obtain ⟨v,hv,pt⟩ := post.find mem
    have member : (occurrences (A.map (change old x)) (B.map (change old x)) old.point).atSide u=some v := by
      rw [←pt,occurrence_side];exact partner_eq (post.order u) hv
    have retained := preferred_old (o:=ownership d old x (opposite d A B old)) (old:=b)
      ⟨u,v,st.occ_target ▸ member,(post.base_id hv).symm.trans (pt ▸ id)⟩
    have eq : c.base=b := by simpa [st.choice] using retained
    exact eq ▸ st.current.primary
  · obtain ⟨⟨base,va⟩,_⟩ := st.ready.indexed.refs _ hp
    have oldPay := payload_old st.ready (side_in st.mem)
    exact st.read was (.inr (Retire.base_away va.toFields oldPay.2).symm)
      (.inl (fun eq => st.ready.indexed.separate _ hp (eq ▸ List.mem_map_of_mem (f:=Cell.addr) (side_in st.mem))))
      (.inl (fun eq => e (st.ready.indexed.uniqueHandle _ hp _ (List.mem_map_of_mem (f:=Cell.point) (side_in st.mem)) eq)))

end DCH.Merger.Physical.SharedHandle.Retained
