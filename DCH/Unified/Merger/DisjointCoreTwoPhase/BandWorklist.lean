module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.FusedBands
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Split)
open DCH.Unified.JoinDelete ArchiveWindow
open scoped Classical

variable {side : Bool} {f g h : Heap} {ys : List SiteData} {w : Word} {s : State}

theorem Pushed.rows (out : Pushed side g w h ys) :
    (∀ z ∈ ys, ReverseTree side h z) ∧
    ∀ tail, Worklist g tail → w = front (tail.map SiteData.addr) →
      Worklist h (ys.reverse ++ tail) := by
  induction out with
  | nil => exact ⟨by simp,fun _ rows _ => rows⟩
  | @cons g h w z zs sep fresh lo hi shape tree _ more ih =>
    let l := bracketL z.lo
    let r := bracketR z.hi
    let row := siteRow z .nil .nil l r w
    let frame := (z.storage ∪ g).insert z.addr row
    have inc : Seed.Contains g frame := fun _ _ lk =>
      Divide.include_insert fresh row _ _ (TieBookWrapper.rightRead sep lk)
    constructor
    · intro y m
      rcases List.mem_cons.mp m with rfl|m
      · apply ReverseTree.mono _ more.contains
        exact ⟨congrArg SiteData.keys shape,congrArg SiteData.owner shape,
          by rw [shape];exact ⟨rfl,rfl⟩,congrArg SiteData.closed shape,tree,
          fun _ _ lk => Divide.include_insert fresh row _ _ (TieBookWrapper.leftRead lk),
          fun m => fresh (Finmap.mem_union.mpr (.inl m))⟩
      exact ih.1 y m
    intro tail rows eq
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    refine ih.2 _ ⟨⟨.nil,.nil,l,r,.nil,.nil,?_,inc _ _ lo,inc _ _ hi⟩,Worklist_mono rows inc⟩ rfl
    rw [← eq];exact Finmap.lookup_insert _

def HasBracket (h : Heap) (z : SiteData) :=
  (∃ w, h.lookup z.addr = some (siteRow z .nil .nil (bracketL z.lo) (bracketR z.hi) w)) ∧
    BracketPaths h z.lo z.hi

theorem Pushed.brackets (out : Pushed side g w h ys) : ∀ z ∈ ys, HasBracket h z := by
  induction out with
  | nil => simp
  | @cons g h w z zs sep fresh _ _ _ _ paths more ih =>
    intro y m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨⟨_,more.contains _ _ (Finmap.lookup_insert _)⟩,
        paths.mono (fun _ _ lk => more.contains _ _
          (Divide.include_insert fresh _ _ _ (TieBookWrapper.rightRead sep lk)))⟩
    exact ih _ m

theorem Pushed.phaseTwo (out : Pushed side f .nil s.heap ys)
    (head : s.reg (port 1) = front (ys.reverse.map SiteData.addr)) (zero : saved s (arg 9) = .nil) :
    let u := candidates side s
    u.reg (port 0) = front (ys.reverse.map SiteData.addr) ∧
    saved u (arg 3) = .nil ∧ saved u (arg 9) = .nil ∧ Worklist u.heap ys.reverse ∧
    ∀ y ∈ ys.reverse, ReverseTree side u.heap y ∧
      saved u (arg 1) = y.flags ∧ saved u (arg 4) = {y with closed := false}.flags := by
  intro u
  obtain ⟨trees,rows⟩ := out.rows
  refine ⟨?_,?_,?_,by change Worklist s.heap ys.reverse;simpa using rows [] trivial rfl,?_⟩
  · simp only [u,candidates,Store.put,Function.update_of_ne (Fusion.separate _ _),Function.update_self,head]
  · simp (disch := apply slots_ne; decide) only
      [u,reg_saved,candidates,Store.put,Function.update_of_ne,Function.update_self]
  · simp (disch := first | exact apart _ _ | exact slots_ne (by decide)) only
      [u,reg_saved,candidates,Store.put,Function.update_of_ne]
    exact zero
  intro y m
  have tree := trees y (List.mem_reverse.mp m)
  refine ⟨tree,?_⟩
  rw [tree.flags.1,tree.flags.2]
  simp (disch := apply slots_ne;decide) only [u,candidates,reg_saved,Store.put,
    Function.update_of_ne,Function.update_self,and_self]

end DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
