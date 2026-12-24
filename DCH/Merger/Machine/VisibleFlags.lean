module

public import DCH.Merger.Machine.MarkStorage
import Mathlib.Tactic

/-! Full physical specification of the old-visibility flag on the
stable handles used during a two-input return. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.VisibleFlags
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice MarkStorage

structure Row where
  shell : ℕ
  handle : ℕ
  seen : Bool
  deriving DecidableEq

def word (r : Row) := if r.seen then Word.ptr r.handle else .nil

def Valid (h : Storage) (dir : ℕ) (rs : List Row) := ∀ r∈rs,
  FingerTree.Code.read h r.shell 2=some (.ptr r.handle) ∧
  FingerTree.Code.read h r.handle 8=some (.ptr dir) ∧
  FingerTree.Code.read h r.handle 2=some (word r)

def ordered (xs : List Row) := (xs.filter fun r => !r.seen).map Row.handle

def marked (h : Storage) (xs : List Row) := xs.foldl (fun k r => if r.seen then k else mark k r.handle) h

theorem mark_keys (h : Storage) (xs : List Row) : (marked h xs).keys=h.keys := by
  induction xs generalizing h with
  | nil => rfl
  | cons r xs ih =>
    simp only [marked,List.foldl_cons] at ih ⊢
    rw [ih]; split <;> simp [mark,set_keys]

theorem marked_read {h : Storage} {xs : List Row} (live : ∀ z∈xs, z.handle∈h.keys) (a : ℕ) (f : Fin 9)
    (keep : f≠2 ∨ a∉xs.map Row.handle) : FingerTree.Code.read (marked h xs) a f=FingerTree.Code.read h a f := by
  induction xs generalizing h with
  | nil => rfl
  | cons r rs ih =>
    change FingerTree.Code.read (marked (if r.seen then h else mark h r.handle) rs) a f=_
    have safe : f≠2 ∨ a∉rs.map Row.handle := keep.imp_right (fun no hz => no (.tail _ hz))
    split
    · exact ih (fun z hz => live _ (.tail _ hz)) safe
    · rw [ih (fun v hv => by simpa only [mark,set_keys] using live v (.tail _ hv)) safe]
      simp only [mark,set_read (live r List.mem_cons_self)]
      split
      · rename_i eq
        exact False.elim (keep.elim (fun ne => ne eq.2) (fun no => no (List.mem_cons.mpr (.inl eq.1))))
      · rfl

theorem Valid.live {h dir xs} (v : Valid h dir xs) {z : Row} (mem : z∈xs) : z.handle∈h.keys := by
  obtain ⟨_,look,_⟩ := fetch (v z mem).2.1
  exact Finmap.mem_of_lookup_eq_some look

theorem Valid.tail {h dir r rs} (v : Valid h dir (r::rs)) : Valid h dir rs := fun z hz => v z (.tail _ hz)

theorem Valid.after_mark {h dir r rs} (v : Valid h dir (r::rs)) (different : r.handle∉rs.map Row.handle)
    (shells : r.handle∉rs.map Row.shell) : Valid (mark h r.handle) dir rs := by
  intro z hz
  have a : z.handle≠r.handle := fun e => different (e ▸ List.mem_map_of_mem (f:=Row.handle) hz)
  have b : z.shell≠r.handle := fun e => shells (e ▸ List.mem_map_of_mem (f:=Row.shell) hz)
  simpa [mark,set_read (v.live List.mem_cons_self),a,b] using v z (.tail _ hz)

end DCH.Merger.Physical.VisibleFlags
