module
public import DCH.Unified.Merger.DisjointCoreWindow.CleanRecords
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

open ArchivePath

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f : Heap} {t : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc}

theorem CleanSplice.survivors
    (out : CleanSplice D r I K u cost b p xs J G flip pkt h f x a lo hi t) :
    ∀ q ∈ I.visible, q ≠ p → ∃ v ∈ x.lane (Tie.leader I K q),
      v.point.pt = q ∧ v.addr = u q ∧ (pins v).live t.heap := by
  obtain ⟨v₀,s,y,w,saved,tab,st,made,joined,_⟩ := out.state
  have part := st.heap
  obtain ⟨_,_,_,_,_,_,_,live,log,idx,det,_⟩ := st.history
  obtain ⟨_,_,_,_,ready,_⟩ := st.stage.history
  intro q mq ne
  obtain ⟨v,mv,pt,addr⟩ := ready.logic.names q mq
  have pt' : v.point.pt = q := by rw [pt]; rfl
  have diff : v ≠ a.pivot := fun eq => ne (by rw [← pt',eq,ready.point];rfl)
  obtain ⟨_,_,span⟩ := ready.near.span
  have mp : a.pivot ∈ x.all := inAll (b:=b) (by simp [span])
  have kept := Pair.move (outside_pivot live log mp (inAll mv) diff)
    (stripped_keys a (tab a.pivot) (det.keys.trans idx.keys))
  refine ⟨v,mv,pt',addr,Pair.move (h:=y.heap) ?_ joined.size⟩
  cases flip
  · have att : Attached D b xs lo hi (stripped a (tab a.pivot) w) (saved ∪ f)
        (mainBank y) (mainBank t) := joined.result
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,sp,_⟩ := att.layout
    change (pins v).live (mainBank y).heap
    rw [sp.eq]
    exact ⟨Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl kept.1))),
      Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl kept.2)))⟩
  obtain ⟨_,_,_,_,same⟩ := made.result
  apply Pair.move (h:=s.heap) _ same
  have sub (i) (m : i ∈ stripped a (tab a.pivot) w) : i ∈ s.heap := by
    simp only [stripped,Anchors.rest,Finmap.mem_erase] at m
    rw [part.eq]
    exact Finmap.mem_union.mpr (.inl m.2.2.2.2)
  exact ⟨sub _ kept.1,sub _ kept.2⟩

theorem CleanSplice.packetRows
    (out : CleanSplice D r I K u cost b p xs J G flip pkt h f x a lo hi t) :
    ∃ vs : List Loc, vs.map Loc.point = packet flip b xs ∧
      (∀ v ∈ vs, v.addr ∈ t.heap) ∧ (flip = true → vs = [lowerLoc a.pivot]) := by
  obtain ⟨v₀,s,y,w,saved,tab,st,made,joined,_⟩ := out.state
  have part := st.heap
  have same : t.heap.keys = y.heap.keys := joined.size
  cases flip
  · have att : Attached D b xs lo hi (stripped a (tab a.pivot) w) (saved ∪ f)
        (mainBank y) (mainBank t) := joined.result
    obtain ⟨_,vs,_,_,_,_,_,pts,acc,bk,_⟩ := att.layout
    refine ⟨vs,pts,fun v mv => ?_,by simp⟩
    rw [← Finmap.mem_keys,same,Finmap.mem_keys]
    exact bk.old (linked_port_live acc v mv)
  refine ⟨_,out.plan.lower rfl,?_,fun _ => rfl⟩
  intro v m
  obtain rfl := List.mem_singleton.mp m
  obtain ⟨_,_,_,_,eq⟩ := made.result
  have rd := st.pivot.1
  change a.pivot.addr ∈ (mainBank t).heap
  rw [← Finmap.mem_keys,joined.size,eq,Finmap.mem_keys]
  change a.pivot.addr ∈ s.heap
  rw [part.eq]
  exact Finmap.mem_union.mpr (.inl (Finmap.mem_of_lookup_eq_some rd.loc))

theorem CleanSplice.names
    (out : CleanSplice D r I K u cost b p xs J G flip pkt h f x a lo hi t)
    (edit : PerturbedEdit I K b p xs J G flip) :
    ∃ u', LaneNames I J G b flip p xs u u' x a lo hi t.heap := by
  obtain ⟨vs,pts,mem,lower⟩ := out.packetRows
  obtain ⟨l,r,span,cur⟩ := out.plan.current
  refine ⟨patchName I u flip vs,?_,by intro yes;rw [patchName,ite_eq_left yes],out.plan.other,
    l,r,vs,span,pts,mem,cur _ pts,?_,lower⟩
  · intro q mq ne
    obtain ⟨v,_,_,eq,keep⟩ := out.survivors q mq ne
    have same : patchName I u flip vs q = u q := by cases flip <;> simp [patchName,mq]
    exact ⟨same,by rw [same,← eq];exact keep.1⟩
  intro q mq fresh
  cases flip
  · have hit : real ∅ b q ∈ vs.map Loc.point := by
      rw [pts]
      exact List.mem_map_of_mem mq
    obtain ⟨v,mv,pt⟩ := List.mem_map.mp hit
    have m : ∃ v ∈ vs, v.point.pt = q := ⟨v,mv,by rw [pt];rfl⟩
    exact ⟨m.choose,m.choose_spec.1,m.choose_spec.2,by simp [patchName,fresh,m]⟩
  have mp := edit.pivot.1
  cases edit
  exact False.elim (fresh ((List.mem_singleton.mp mq).symm ▸ mp))

end DCH.Unified.Merger.DisjointCoreWindow
