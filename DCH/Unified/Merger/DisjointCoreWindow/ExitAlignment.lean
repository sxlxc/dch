module
public import DCH.Unified.Merger.DisjointCoreWindow.MarkPacket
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

open PerturbCmp Overlay

/-- Put the two facing locators in a specified order, without touching
the two locators that define the ray. -/
def hitPair (l : Line) (v w : Loc) : Line := {l with hitA := some v,hitB := some w}

theorem reverseMeet (a b c d : Point) :
    homMeet a b d c =
      let m := homMeet a b c d
      (-m.1,-m.2.1,-m.2.2) := by
  simp only [homMeet,homCross,homLine,Prod.mk.injEq]
  constructor
  · ring
  constructor <;> ring

theorem exit_swap (l : Line) (v w : Loc) (t : Params) (z : Point) :
    (hitPair l v w).exitAt t z ↔ (hitPair l w v).exitAt t z := by
  simp [Line.exitAt,hitPair]
  rw [reverseMeet (l.a.eval t) (l.b.eval t) (v.eval t) (w.eval t)]
  simp

variable {S T : Finset Point} {G : Finset Shortcut}

/-- Geometric matching is insensitive to the order of the two hit
caches. The reverse index uses an ordered edge. -/
theorem matches_swap (b : BoundRec) (l : Line) (v w : Loc) (t : Params)
    (high : Bool) (e : SiteEnd S T G) :
    BoundRec.matches t high {b with line := some (hitPair l v w)} e ↔
    BoundRec.matches t high {b with line := some (hitPair l w v)} e := by
  cases e with
  | equality => simp [BoundRec.matches,hitPair]
  | selected c =>
    simp only [BoundRec.matches,Option.mem_def,Option.some.injEq,exists_eq_left']
    rw [exit_swap]
    rfl

theorem hitPair_hits (b : BoundRec) (l : Line) (v w : Loc) (edge : Loc → Loc → Prop) :
    BoundRec.hits {b with line := some (hitPair l v w)} edge ↔
      b.kind = .established ∧ edge v w := by simp [BoundRec.hits,hitPair]

theorem oriented_segment (x : Data) (d : Bool) (b : BoundRec) (l : Line)
    (v w : Loc) (kind : b.kind = .established) (ne : v ≠ w)
    (adj : ∃ pre post, x.lane d = pre ++ v :: w :: post) :
    BoundRec.hits {b with line := some (hitPair l v w)} (x.segment d v) ∧
    ¬ BoundRec.hits {b with line := some (hitPair l w v)} (x.segment d v) := by
  rw [hitPair_hits,hitPair_hits]
  exact ⟨⟨kind,rfl,adj⟩,fun hit => ne hit.2.1.symm⟩

end DCH.Unified.Merger.DisjointCoreWindow
