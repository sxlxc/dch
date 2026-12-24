module

public import DCH.Hull.ChartGroupQueue
import Mathlib.Tactic

/-! Enqueue a leaf or a pair by filling the blank row and allocating
the next blank. All earlier rows and the entire caller heap survive. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical

open Arena (front)
open Kinetic.Tournament
variable {j h : ℕ} {m k z frame : Rows 6} {a b c : ℕ} {ids js : List ℕ}

variable {xs ys zs : List Cell} {x y : Cell} {s t : Mem} {u : Item}

def extend (m : Rows 6) (a b : ℕ) (u : Item) :=
  (m.insert b blank).insert a (u.write b)

theorem Buffer.start (h : a∉m) : Buffer m (m.insert a blank) [] a := by
  refine ⟨trivial,Finmap.lookup_insert _,by simp,?_,?_,?_⟩
  · simpa using h
  · exact fun i hi => Finmap.lookup_insert_of_ne _ (fun e => h (e ▸ hi))
  · intro i hi
    rcases Finmap.mem_insert.mp hi with rfl|hi
    · exact .inr (.head _)
    · exact .inl hi

theorem Buffer.live (ok : Buffer frame m xs a) :
    ∀i∈xs.map Cell.addr++[a],i∈m := by
  intro i hi
  rcases List.mem_append.mp hi with old|now
  · exact ok.line.live _ old
  · obtain rfl := List.mem_singleton.mp now
    exact Finmap.mem_of_lookup_eq_some ok.hole

theorem Buffer.earlier (ok : Buffer frame m xs a) : a∉xs.map Cell.addr :=
  fun hi => (List.nodup_append.mp ok.fresh).2.2 a hi a (.head _) rfl

theorem Buffer.old (ok : Buffer frame m xs a) (i) (hi : i∈frame) : i∈m := by
  rw [Finmap.mem_iff,ok.keep i hi]
  exact Finmap.mem_iff.mp hi

theorem extend_read (free : b∉m) (i) (live : i∈m) (ne : i≠a) :
    (extend m a b u).lookup i=m.lookup i :=
  (Finmap.lookup_insert_of_ne _ ne).trans
    (Finmap.lookup_insert_of_ne _ (fun eq => free (eq ▸ live)))

theorem Buffer.push (ok : Buffer frame m xs a) (free : b∉m) (u : Item) :
    Buffer frame (extend m a b u) (xs++[⟨a,u⟩]) b := by
  have live := Finmap.mem_of_lookup_eq_some ok.hole
  have apart : b≠a := fun e => free (e.symm ▸ live)
  have outside : a∉frame := ok.outside _ (List.mem_append_right _ (.head _))
  refine ⟨ok.line.push ?_ u (Finmap.lookup_insert _),
    (Finmap.lookup_insert_of_ne _ apart).trans (Finmap.lookup_insert _),?_,?_,?_,?_⟩
  · intro i hi
    exact extend_read free i (ok.line.live i hi) (fun e => ok.earlier (e ▸ hi))
  · rw [List.map_append,List.map_singleton]
    refine List.nodup_append.mpr ⟨ok.fresh,by simp,?_⟩
    intro i hi j hj eq
    obtain rfl := List.mem_singleton.mp hj
    exact free (eq ▸ ok.live i hi)
  · rw [List.map_append,List.map_singleton]
    intro i hi
    rcases List.mem_append.mp hi with old|new_
    · exact ok.outside _ old
    · obtain rfl := List.mem_singleton.mp new_
      exact fun h => free (ok.old _ h)
  · exact fun i hi => (extend_read (a:=a) (u:=u) free i (ok.old i hi) (fun eq => outside (eq ▸ hi))).trans
      (ok.keep i hi)
  · rw [List.map_append,List.map_singleton]
    intro i hi
    rcases Finmap.mem_insert.mp hi with rfl|hi
    · exact .inr (List.mem_append_left _ (List.mem_append_right _ (.head _)))
    rcases Finmap.mem_insert.mp hi with rfl|hi
    · exact .inr (List.mem_append_right _ (.head _))
    exact (ok.span _ hi).imp_right (List.mem_append_left _)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group
