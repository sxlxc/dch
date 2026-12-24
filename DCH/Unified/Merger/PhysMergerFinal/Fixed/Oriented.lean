module
public import DCH.Unified.Merger.PhysMergerFinal.Fixed.Retain
public import DCH.Unified.Merger.TwoPhaseEngine.ChildBounds
import Mathlib.Tactic

/-! A ray descriptor either refers to an unchanged oriented edge, or receives the two adjacent replacement locators. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f s out} {z : SiteData}
  {east : Bool} {value low high : Word}

variable {y : SiteData}

namespace Fixed
open Launch (oldInner oldOuter edited family)
open DisjointCoreCreate.Anchors
open CutList

variable {line : Line} {a d : Loc} {τ : Params}

def Revision (w : Work root I J K G u b flip p xs h f s out)
    (east : Bool) (before after_ : BoundRec) :=
  after_.kind = .established → before.kind = .established ∧ ∃ l ∈ before.line,
    let rows := w.lo :: (w.vs ++ [w.hi])
    (after_.line = some l ∧ ∀ a d, pair rows a d → Safe w.data b l east a d ≠ true) ∨
      ∃ a d, pair rows a d ∧ after_.line = some (DisjointCoreTwoPhase.Scan.record l a (some d) none)

theorem Checked.revision (check : Checked w z east y) :
    Revision w east (boundary z east) (boundary y east) := by
  rcases check with ⟨kind,rfl⟩|⟨kind,l,stored,⟨rfl,no⟩|⟨a,d,seq,_,rfl⟩⟩
  · exact fun eq => Kind.noConfusion (kind.symm.trans eq)
  · exact fun _ => ⟨kind,l,stored,.inl ⟨stored,no⟩⟩
  exact fun _ => ⟨kind,l,stored,.inr ⟨a,d,seq,by cases east <;> rfl⟩⟩

theorem old_oriented (w : Work root I J K G u b flip p xs h f s out)
    (mem : z ∈ stream false w.hist) (kind : (boundary z east).kind = .established)
    (stored : line ∈ (boundary z east).line) (one : a ∈ line.hitA) (two : d ∈ line.hitB) :
    ColumnRay.Oriented w.x b a d := by
  obtain ⟨_,_,post⟩ := w.post.slab
  obtain ⟨_,e,_,_,_,_,_,order,_⟩ := w.ordered.exists
  obtain ⟨_,batch⟩ := order.opened
  obtain ⟨_,old,_,_,_,_,ch,_⟩ := batch.source mem
  obtain ⟨orig,m,rfl⟩ := List.mem_map.mp old
  have source : orig ∈ w.x.archive (!b) := (e.toSlab.archive m).1
  have key : boundary z east ∈ [orig.lo,orig.hi] := by
    cases east
    · exact List.mem_cons.mpr (.inl ch.bounds.1)
    exact List.mem_cons.mpr (.inr (List.mem_singleton.mpr ch.bounds.2))
  have o := post.logical.oriented _ _ source _ key kind _ stored _ one _ two
  rw [Bool.not_not] at o
  exact o

theorem current_pair (w : Work root I J K G u b flip p xs h f s out)
    (seq : pair (w.lo :: (w.vs ++ [w.hi])) a d) :
    ColumnRay.Oriented w.data b a d := by
  obtain ⟨l,r,_,eq⟩ := w.post.model.span
  have path : w.data.lane b = l ++ (w.lo :: (w.vs ++ [w.hi])) ++ r := by simp [eq]
  obtain ⟨m,n,e⟩ := seq
  exact .inl ⟨rfl,l++m,n++r,by simp [path,e]⟩

def Pairs (w : Work root I J K G u b flip p xs h f s out) (line : Line) :=
  ∀ a ∈ line.hitA, ∀ d ∈ line.hitB, ColumnRay.Oriented w.data b a d

theorem retained_pairs (mem : z ∈ stream false w.hist)
    (edit : PerturbedEdit I K b p xs J G flip)
    (kind : (boundary z east).kind = .established)
    (stored : line ∈ (boundary z east).line) :
    ∀ᶠ τ in levels,
    (∀ a d, pair (w.lo :: (w.vs ++ [w.hi])) a d → Safe w.data b line east a d ≠ true) →
    ∀ q : PointCertificate (oldInner w τ) (edited w τ) (family w τ),
      Adjacent (upperVertices (oldInner w τ)) (line.a.eval τ) (line.b.eval τ) →
      (endpoint east line.a line.b).eval τ = q.origin →
      line.exitAt τ (facing q east) → Pairs w line := by
  by_cases no : ∀ a d, pair (w.lo :: (w.vs ++ [w.hi])) a d → Safe w.data b line east a d ≠ true
  · cases first : line.hitA with
    | none => filter_upwards with τ; simp [Pairs,first]
    | some a =>
      cases last : line.hitB with
      | none => filter_upwards with τ; simp [Pairs,last]
      | some d =>
        have ori := old_oriented w mem kind stored (a:=a) (d:=d) first last
        filter_upwards [touch_current edit ori first last,rejected w no] with τ now off
        intro _ q edge org hit
        have ban := off q edge org
        have valid := (now _ (raw q east) ban.1 hit).resolve_right ban.2
        simpa [Pairs,first,last] using valid
  filter_upwards with τ
  exact fun bad => (no bad).elim

end Fixed
end DCH.Unified.Merger.PhysMergerFinal.Start
