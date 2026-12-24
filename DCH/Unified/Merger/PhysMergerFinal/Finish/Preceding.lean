module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.NormalizeFeeds
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexDomain
import Mathlib.Tactic

/-! Reading an archive in reverse, including the crossing rows in wire order. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Unified.JoinDelete DisjointCore DisjointCoreBack
open TieBookWrapper (Heap Row Split)
open GuardWindowBridge.Schedule
open FingerTree24Mut (Step)
open scoped Classical
open _root_.DCH.Unified.Merger.PhysMergerFinal.Finish.Normal (Predecessors)
open DisjointCoreWindow.ArchivePath (Walk Both)
variable {h g : Heap} {p : Word} {l r : List ℕ}

theorem same_walk {l r : List ℕ} {j : Fin 10} (a : Walk h j l) (b : Walk h j r)
    (eq : front l = front r) : l = r := by
  induction l generalizing r with
  | nil => cases r <;> first | rfl | contradiction
  | cons i l ih =>
    cases r with
    | nil => contradiction
    | cons j r =>
      obtain rfl := Word.ptr.inj (show Word.ptr i = .ptr j from eq)
      obtain ⟨q,m,v⟩ := a.1
      obtain ⟨z,n,w⟩ := b.1
      obtain rfl := Option.some.inj (m.symm.trans n)
      exact congrArg (i :: ·) (ih a.2 b.2 (v.symm.trans w))


theorem reverse_walk (prev : Predecessors h .nil l) : Walk h 0 l.reverse := by
  suffices ∀ w : List ℕ, Predecessors h (front w) l → Walk h 0 w → Walk h 0 (l.reverse ++ w) from
    by simpa using this [] prev trivial
  clear prev
  induction l with
  | nil => exact fun _ _ walk => walk
  | cons i is ih =>
    intro w old walk
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (i::w) old.2 ⟨old.1,walk⟩

open CrossingWire
namespace Previous
def Series : Word → List (ℕ × Row) → Prop
  | _, [] => True
  | p, (i,r)::rs => r 0 = p ∧ Series (.ptr i) rs

theorem append {rs : List (ℕ × Row)} {j} {w : Row}
    (valid : Series p rs)
    (back : w 0 = if rs.isEmpty then p else optPtr ((rs.map Prod.fst).getLast?)) :
    Series p (rs ++ [(j,w)]) := by
  induction rs generalizing p with
  | nil => exact ⟨back,trivial⟩
  | cons x xs ih =>
    obtain ⟨i,v⟩ := x
    refine ⟨valid.1,ih valid.2 ?_⟩
    cases xs <;> exact back

theorem predecessors {rs : List (ℕ × Row)}
    (stored : Tape h 1 rs) (valid : Series p rs) :
    Predecessors h p (rs.map Prod.fst) := by
  induction rs generalizing p with
  | nil => trivial
  | cons e es ih =>
    obtain ⟨i,r⟩ := e
    exact ⟨⟨_,stored.1,(Function.update_of_ne (by decide : (0 : Fin 10) ≠ 1) ..).trans valid.1⟩,
      ih stored.2 valid.2⟩

def Check (ps : List Item) := ∀ d, Series .nil (sideTape ps d)
theorem extend {s : WireStore} {e : Event} {q : Edges} {ps : List Item}
    (ok : Check ps) : Check (ps ++ [newItem s e q ps]) := by
  intro d
  rw [sideTape,List.filter_append,List.map_append,List.filter_cons]
  split
  next match_ =>
    have eq : q.source.side = d := beq_iff_eq.mp match_
    subst d
    apply append (ok _)
    change optPtr (sideIds ps q.source.side).getLast? = _
    cases he : sideTape ps q.source.side <;> simp [sideIds,he,optPtr]
  simpa only [sideTape,List.filter_nil,List.map_nil,List.append_nil] using ok d

end Previous

end DCH.Unified.Merger.PhysMergerFinal.Finish
