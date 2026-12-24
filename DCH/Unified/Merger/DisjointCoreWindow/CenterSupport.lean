module
public import DCH.Unified.Merger.DisjointCoreWindow.ClipFrame
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace CutList

open SymbolicApply Scrubbing
variable {s t : Store R_win 10} {x : Data} {r : ℕ} {a : Anchors} {lo hi : Loc}
  {core h f : Heap} {alive b : Bool} {B : Inputs} {params : Params} {view : SpliceView}
  {U : Finset Point} {c : Cut}

/-- A cut strictly spanning the pivot has both endpoints outside the removed
singleton. Every fresh upper vertex lies strictly between those same endpoints. -/
theorem spans_fresh {S : Finset Point} {k : Shortcut} (ok : view.Valid S U)
    (left : k.left ∈ upperVertices S) (right : k.right ∈ upperVertices S)
    (hit : k.height view.old.1 < view.old.2) :
    ∀ q ∈ view.fresh, k.height q.1 < q.2 := by
  let l := view.prefixPart ++ view.leftEnd.toList
  let r := view.rightEnd.toList ++ view.suffixPart
  have old : view.oldList = l ++ view.old :: r := by simp [l,r,SpliceView.oldList]
  have new_ : view.newList = l ++ view.fresh ++ r := by simp [l,r,SpliceView.newList]
  have inside := (strict_iff_inside left right ok.old_vertex).mp hit
  have inc := ok.before.increasing
  have ml := (ok.before.vertices _).mpr left
  have mr := (ok.before.vertices _).mpr right
  rw [old] at inc ml mr
  obtain ⟨_,tail,pre⟩ := List.pairwise_append.mp inc
  have first : k.left ∈ l := by
    rcases List.mem_append.mp ml with m|m
    · exact m
    rcases List.mem_cons.mp m with e|m
    · exact (inside.1.ne (congrArg Prod.fst e)).elim
    exact (inside.1.asymm ((List.pairwise_cons.mp tail).1 _ m)).elim
  have last : k.right ∈ r := by
    rcases List.mem_append.mp mr with m|m
    · exact (inside.2.asymm (pre _ m _ List.mem_cons_self)).elim
    exact (List.mem_cons.mp m).resolve_left fun e => inside.2.ne (congrArg Prod.fst e.symm)
  have after := ok.after.increasing
  rw [new_] at after
  obtain ⟨prior,_,end_⟩ := List.pairwise_append.mp after
  intro q mq
  have vert (p) (m : p ∈ l ++ view.fresh ++ r) : p ∈ upperVertices U :=
    (ok.after.vertices p).mp (new_.symm ▸ m)
  exact (strict_iff_inside (k:=k) (vert _ (by simp [first])) (vert _ (by simp [last]))
    (vert q (by simp [mq]))).mpr
      ⟨(List.pairwise_append.mp prior).2.2 _ first _ mq,end_ _ (List.mem_append_right _ mq) _ last⟩

theorem TestCase.nonempty_keeps (tst : TestCase x b a lo hi params B U view)
    (_graph : Graph x r h) (chords : Chords x b) (fresh : view.fresh ≠ []) : expired x params b U = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro c m
  obtain ⟨mem,k,ev,off⟩ := Finset.mem_filter.mp m
  have mc := List.mem_toFinset.mp mem
  have mp := tst.lane (by simp : a.pivot ∈ [lo,a.pivot,hi])
  have dir := tst.direction
  obtain ⟨owner,none⟩ := (expires_iff dir mp tst.old tst.valid mc ev).mp off
  obtain ⟨l,eq,above⟩ := (dir.owners _ mp _ mc).mp owner
  obtain rfl := Option.some.inj (eq.symm.trans ev)
  obtain ⟨ml,mr⟩ := chord_points chords mc
  have upper (v : Loc) (mv : v.point ∈ (x.lane b).map Loc.point) : v.eval params ∈ upperVertices (B.side b).toFinset :=
    (tst.valid.before.vertices _).mp ((tst.valid.before.inputs _).mpr (by
      rw [List.mem_toFinset,← dir.source]
      obtain ⟨w,m,e⟩ := List.mem_map.mp mv
      exact List.mem_map.mpr ⟨w,m,by simp only [Loc.eval,e]⟩))
  obtain ⟨q,mq⟩ := List.exists_mem_of_ne_nil _ fresh
  refine none q (by simp [SpliceView.patch,mq]) ?_
  unfold SymbolicCreate.SymShortcut.evalOption at ev
  split at ev
  · cases Option.some.inj ev
    exact spans_fresh tst.valid (upper _ ml) (upper _ mr) (by rw [tst.old];exact above) q mq
  contradiction

end CutList

end DCH.Unified.Merger.DisjointCoreWindow
