module
public import DCH.Unified.Merger.DisjointCoreWindow.Accounting
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

open ArchivePath

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f : Heap} {t : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc}

theorem SplicedWindow.survivors
    (out : SplicedWindow D r I K u cost b p xs J G flip pkt h f x a lo hi t) :
    ∀ q ∈ I.visible, q ≠ p → ∃ v ∈ x.lane (Tie.leader I K q),
      v.point.pt = q ∧ v.addr = u q ∧ (pins v).live t.heap := by
  obtain ⟨s,y,old,base,k,tab,w,saved,cl,live,log,det,part,_,made,joined,_⟩ := out.state
  obtain ⟨_,_,_,_,_,_,_,prior,_⟩ := cl.state
  obtain ⟨_,_,_,_,ready,_⟩ := prior.history
  intro q mq ne
  obtain ⟨v,mv,pt,addr⟩ := ready.logic.names q mq
  have pt' : v.point.pt = q := by rw [pt]; rfl
  have diff : v ≠ a.pivot := fun eq => ne (by rw [← pt',eq,ready.point];rfl)
  obtain ⟨_,_,span⟩ := ready.near.span
  have mp : a.pivot ∈ x.all := inAll (b:=b) (by simp [span])
  have kept := Pair.move (outside_pivot live log mp (inAll mv) diff)
    (stripped_keys a (tab a.pivot) det.keys)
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

theorem linked_port_live {s : TieBookWrapper.Mem} {vs : List Loc} {ads : List ℕ}
    (access : PatchAccess s f vs ads) (v : Loc) (mv : v ∈ vs) : v.addr ∈ s.heap := by
  have each {ls ns : List ℕ}
      (ps : List.Forall₂ (fun i j => ∃ r, s.heap.lookup i = some r ∧ r 5 = .ptr j) ls ns) :
      ∀ i ∈ ls, i ∈ s.heap := by
    induction ps with
    | nil => simp
    | cons hit _ ih =>
      intro i m
      rcases List.mem_cons.mp m with rfl|n
      · obtain ⟨_,lk,_⟩ := hit
        exact Finmap.mem_of_lookup_eq_some lk
      exact ih _ n
  exact each access.paired _ (List.mem_map_of_mem mv)

theorem SplicedWindow.packetRows
    (out : SplicedWindow D r I K u cost b p xs J G flip pkt h f x a lo hi t) :
    ∃ vs : List Loc, vs.map Loc.point = packet flip b xs ∧
      (∀ v ∈ vs, v.addr ∈ t.heap) ∧ (flip = true → vs = [lowerLoc a.pivot]) := by
  obtain ⟨s,y,old,base,k,tab,w,saved,cl,live,log,det,part,_,made,joined,_⟩ := out.state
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
  obtain ⟨_,_,_,_,_,_,_,prior,_⟩ := cl.state
  obtain ⟨_,_,_,_,ready,_⟩ := prior.history
  have rd := det.pivot live log ready.loc
  change a.pivot.addr ∈ (mainBank t).heap
  rw [← Finmap.mem_keys,joined.size,eq,Finmap.mem_keys]
  change a.pivot.addr ∈ s.heap
  rw [part.eq]
  exact Finmap.mem_union.mpr (.inl (Finmap.mem_of_lookup_eq_some rd.loc))

end DCH.Unified.Merger.DisjointCoreWindow
