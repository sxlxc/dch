module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SingleTip
import Mathlib.Tactic

/-! Chord renewal from a splice of the physical definition list.
Only the fresh copy stream and the two surviving exterior slices
can provide definitions after the hook operation. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Start
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f s out} {z : SiteData}
  {east : Bool} {value : Word}


open DisjointCoreBack
variable {d : Bool} {y : Data} {c : Cut} {l : Slab.Plan}

theorem simple_cuts (w : Work root I J K G u b flip p xs h f s out) (d : Bool) :
    ((w.data.cuts d).map Cut.addr).Nodup := by
  obtain ⟨_,_,_,live,_⟩ := (before w).physical
  have distinct : ((w.x.cuts d).map Cut.addr).Nodup := by
    have nd := (List.nodup_append.mp (List.nodup_append.mp
      (List.nodup_cons.mp live.graph.unique).2).1).2.1
    exact ((Cut.addr_sub _).nodup nd).sublist (by
      cases d
      · exact (List.sublist_append_left ..).map _
      exact (List.sublist_append_right ..).map _)
  have addr := congrArg (List.map Prod.fst) (w.post.model.retained d)
  simp only [List.map_map,Function.comp_def] at addr
  rw [addr]
  unfold CutList.retainedCuts
  split
  · exact distinct.sublist ((List.filter_sublist).map _)
  exact distinct

/-- A specification on the splice of the cut list. The survivor rows
may have changed hit lists and the new copy may use released addresses. -/
def Carries (w : Work root I J K G u b flip p xs h f s out) (d : Bool)
    (l : Slab.Plan) (y : Data) : Prop :=
  l.w.vertices ⊆ source J G d ∧
  ∃ west cs east, w.data.cuts d = west ++ cs ++ east ∧ l.old = cs.map Cut.addr ∧
    (y.cuts d).map Cut.symbolic ⊆ (west ++ east).map Cut.symbolic ++ l.w.result.2

theorem Carries.of_prep {j : Fin 10} {hi : Bool} {v : TieBookWrapper.Mem}
    {a : BackChain.Preparation j hi v} (eq : l = a.plan)
    (vertices : a.vs ⊆ w.data.lane d) {lo right : List Cut}
    (split : w.data.cuts d = lo ++ a.cs ++ right)
    (post : (y.cuts d).map Cut.symbolic ⊆ (lo ++ right).map Cut.symbolic ++ a.w.result.2) :
    Carries w d l y := by
  obtain ⟨_,_,window,old,_⟩ := a.spec
  subst l
  refine ⟨?_,lo,a.cs,right,split,old,by rw [window];exact post⟩
  rw [window,a.input.scratch.points,←w.post.model.src]
  exact List.map_subset _ vertices

theorem Carries.origin (splice : Carries w d l y) (m : c ∈ y.cuts d) :
    (c.left.point ∈ source J G d ∧ c.right.point ∈ source J G d) ∨
    ∃ z ∈ w.data.cuts d, z.addr ∉ l.old ∧ c.symbolic = z.symbolic := by
  obtain ⟨vertices,west,cs,hi,eq,old,rows⟩ := splice
  rcases List.mem_append.mp (rows (List.mem_map_of_mem m)) with kept|fresh
  · obtain ⟨z,mz,sym⟩ := List.mem_map.mp kept
    have simple := simple_cuts w d
    rw [eq,List.map_append,List.map_append,List.nodup_append,List.nodup_append] at simple
    have hot := List.mem_map_of_mem (f:=Cut.addr) mz
    have off : z.addr ∉ l.old := by
      rw [old]
      intro bad
      rw [List.map_append] at hot
      rcases List.mem_append.mp hot with a|b
      · exact simple.1.2.2 _ a _ bad rfl
      exact simple.2.2 _ (List.mem_append_right _ bad) _ b rfl
    refine .inr ⟨z,?_,off,sym.symm⟩
    rw [eq]
    exact (List.mem_append.mp mz).elim
      (fun h => List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _)
  have pts := new_vertex fresh
  exact .inl ⟨vertices pts.1,vertices pts.2⟩

theorem Carries.chords (splice : Carries w d l y)
    (edit : PerturbedEdit I K b p xs J G flip)
    (old : Chords w.x d) (src : (y.lane d).map Loc.point = source J G d)
    {west right : Tip.Register} (seen : Tip.Seen w west right)
    (retire : d = b → Tip.picked west right ⊆ l.old) :
    Chords y d := by
  intro c mc
  rw [src]
  rcases splice.origin mc with fresh|⟨z,mz,off,sym⟩
  · exact fresh
  obtain ⟨k,mk,addr,left,right'⟩ := w.post.model.cuts d _ mz
  have mem := (CutList.retained_mem.mp mk).1
  have gone (eq : d = b) : Avoids w.a.pivot.point k.symbolic := by
    subst d
    by_contra bad
    apply off
    rw [addr]
    exact retire rfl ((seen.exact old edit).mpr ⟨k,mem,rfl,bad⟩)
  have l : c.left.point = k.left.point := by
    rw [←left];exact congrArg SymbolicCreate.SymShortcut.left sym
  have r : c.right.point = k.right.point := by
    rw [←right'];exact congrArg SymbolicCreate.SymShortcut.right sym
  rw [l,r]
  exact ⟨lane_retains w (old k mem).1 (fun e => (gone e).1),
    lane_retains w (old k mem).2 (fun e => (gone e).2)⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish
