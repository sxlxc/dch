module
public import DCH.Unified.Merger.DisjointCoreWindow.CutDecision
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath

variable {x : Data} {r : ℕ} {h : Heap} {d : Bool} {I J : Inputs} {t : Params}
  {a : Anchors} {lo hi v w : Loc} {s : Store R_win 10}
  {z : SiteData} {b : BoundRec} {l : Line}

theorem pivot_predecessor (graph : Graph x r h)
    (n : DisjointCoreFront.Neighbors x d a lo hi)
    (e : x.segment d v v a.pivot) : v = lo := by
  obtain ⟨l,u,span⟩ := n.span
  obtain ⟨k,j,edge⟩ := e.2
  have pos (p q : List Loc) (eq : x.lane d = p ++ a.pivot::q) :
      (x.lane d).idxOf a.pivot = p.length := by
    have nd := lane_nodup graph d
    rw [eq] at nd ⊢
    have off := fun m => (List.nodup_append.mp nd).2.2 _ m _ List.mem_cons_self rfl
    rw [List.idxOf_append_of_notMem off,List.idxOf_cons_self,Nat.add_zero]
  have old : x.lane d = (l ++ [lo]) ++ a.pivot :: hi :: u := by simp [span]
  have hit : x.lane d = (k ++ [v]) ++ a.pivot :: j := by simp [edge]
  have same := (List.append_inj (hit.symm.trans old) ((pos _ _ hit).symm.trans (pos _ _ old))).1
  simpa using congrArg List.getLast? same

/-- A surviving opposite descriptor cannot reference the removed locator
at either end of a two-ended established hit. -/
theorem affected_oriented (orient : OrientedHits x) (graph : Graph x r h)
    (pad : TieBookWrapper.Padded I J) (cert : Certificate t J x) (chords : Chords x d)
    (n : DisjointCoreFront.Neighbors x d a lo hi)
    (sel : ∀ j, selected s j ↔ relevant x lo a.pivot hi j)
    (mz : z ∈ x.archive (!d)) (mb : b ∈ [z.lo,z.hi]) (kind : b.kind = .established)
    (line : l ∈ b.line) (ma : v ∈ l.hitA) (mc : w ∈ l.hitB)
    (touch : v = a.pivot ∨ w = a.pivot) :
    Word.ptr z.addr ∈ sitePorts.map (windowBank s).reg := by
  apply (port_cover graph (anchor_lane n) sel).mpr
  have hit (edge : Loc → Loc → Prop) (pair : edge v w) :
      z.addr ∈ (hitList (x.archive (!d)) edge).toFinset := by
    have hb : b.hits edge := ⟨kind,l,line,v,ma,w,mc,pair⟩
    refine List.mem_toFinset.mpr (mem_hitList.mpr ⟨z,mz,rfl,?_⟩)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mb
    exact mb.elim (fun eq => .inl (eq ▸ hb)) (fun eq => .inr (eq ▸ hb))
  have ordered := orient _ _ mz _ mb kind _ line _ ma _ mc
  rw [Bool.not_not] at ordered
  rcases ordered with edge|⟨c,m,left,right⟩
  · apply Finset.mem_union_left
    apply Finset.mem_union_right
    refine Finset.mem_biUnion.mpr ⟨v,?_,hit _ edge⟩
    rcases touch with eq|eq
    · simp [eq]
    simp [pivot_predecessor graph n (eq ▸ edge)]
  apply Finset.mem_union_right
  refine Finset.mem_biUnion.mpr ⟨c,?_,hit _ (show c.edge v w from ⟨left.symm,right.symm⟩)⟩
  obtain ⟨k,ev,_⟩ := cut_eval (cert.directions d) m
  obtain ⟨u,y,vl,vr⟩ := cut_vertices graph (cert.directions d) pad.legal chords m ev
  apply direct_of_contact graph pad cert chords n m ev (v:=a.pivot) (by simp)
  rw [k.extent_of_vertices vl vr,u,y,left,right]
  have le := (cert.directions d).valid _ m
  rw [left,right] at le
  rcases touch with rfl|rfl
  · exact ⟨le_rfl,le.le⟩
  exact ⟨le.le,le_rfl⟩

end DCH.Unified.Merger.DisjointCoreWindow
