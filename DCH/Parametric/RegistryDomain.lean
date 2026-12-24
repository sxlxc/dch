module

public import DCH.Parametric.RegistryGrow
import Mathlib.Tactic

/-! Within an epoch the registry adds sites monotonically. Every stored
reference then names an allocated site and every unused logical reference
still has its initial self-links. -/
@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Registry.Native
open Incidence
open scoped Classical

structure Local (D : Finset Ref) (f : Ref→Ref) : Prop where
  sends : ∀x∈D,f x∈D
  outside : ∀x,x∉D → f x=x

theorem Local.update {D f x y} (a : Local D f) (hx : x∈D) (hy : y∈D) : Local D (Function.update f x y) := by
  constructor
  · intro i hi;by_cases eq : i=x <;> simp [eq,hy,a.sends i hi]
  · intro i hi;exact (Function.update_of_ne (fun (eq : i=x) => hi (eq ▸ hx)) ..).trans (a.outside _ hi)

theorem Local.grow {D f} (a : Local D f) (x : Ref) : Local (insert x D) f := by
  constructor
  · intro i hi
    by_cases live : i∈D
    · exact Finset.mem_insert_of_mem (a.sends i live)
    · rw [a.outside _ live];exact hi
  · intro i hi;exact a.outside _ (fun old => hi (Finset.mem_insert_of_mem old))

def LinksIn (D : Finset Ref) (m : Fields) := Local D m.next ∧ Local D m.prev
def Closed (c : Directory) (s : State) := ∀k : Lane,LinksIn c.nodes.live (k.get s)

theorem removed_in {d m book} (inside : LinksIn d.live m) (rep : Incidence.Rep m book) (scope : Incidence.Native.Scoped d book)
    (i : ℕ) : LinksIn d.live (unlink m i).ret := by
  cases own : m.owner i with
  | none => simpa [unlink,own] using inside
  | some u =>
    obtain ⟨_,prev,next,_⟩ := scope.neighbors rep own
    exact ⟨by simpa [unlink,own] using inside.1.update prev next,by simpa [unlink,own] using inside.2.update next prev⟩

theorem retarget_in {c k m book} (inside : LinksIn c.nodes.live m) (rep : Incidence.Rep m book)
    (scope : Incidence.Native.Scoped (c.sites k) book) {i} (line : Ref.line i∈c.nodes.live) (dest : Option ℕ)
    (room : Room c dest) : LinksIn c.nodes.live (retarget m i dest).ret := by
  obtain ⟨next,prev⟩ := removed_in inside rep scope i
  cases dest with
  | none => exact ⟨next,prev⟩
  | some u =>
    have head := room u rfl
    have after_ := next.sends _ head
    exact ⟨(next.update head line).update line after_,(prev.update after_ line).update line head⟩

theorem Closed.put {c s v} {k : Lane} (old : Closed c s) (incoming : LinksIn c.nodes.live v) : Closed c (k.put s v) := by
  intro j;rw [Lane.get_put];split <;> first | exact incoming | exact old j

theorem Closed.edit {c e h s} (old : Closed c s) (at_ : At c e h s) (w : Field) {i} (line : Ref.line i∈c.nodes.live)
    (dest : Option ℕ) (room : Room c dest) : Closed c (Registry.edit w s i dest).ret := by
  obtain ⟨a,ra,sa⟩ := at_.books (selected w)
  obtain ⟨z,rz,sz⟩ := at_.books .settled
  have selected_ := retarget_in (old (selected w)) ra sa line dest room
  have applied (d) (hd : Room c d) := retarget_in (old .settled) rz sz line d hd
  cases w with
  | actual => exact (old.put (k:=.actual) selected_).put (k:=.settled) (applied _ (agree_room room))
  | canonical => exact (old.put (k:=.canonical) selected_).put (k:=.settled) (applied _ (agree_room (at_.room .actual i)))

theorem unused_count {c e h s u} {k : Lane} (at_ : At c e h s) (new_ : Ref.head u∉c.nodes.live) : (k.get s).count u=0 := by
  obtain ⟨book,rep,scope⟩ := at_.books k
  rw [rep.size]
  cases eq : book u with
  | nil => rfl
  | cons i xs => exact (new_ (scope u i (eq ▸ List.mem_cons_self)).1).elim

theorem unused_owner {c e h s i} {k : Lane} (at_ : At c e h s) (new_ : Ref.line i∉c.nodes.live) : (k.get s).owner i=none := by
  obtain ⟨book,rep,scope⟩ := at_.books k
  cases eq : (k.get s).owner i with
  | none => rfl
  | some u => exact (new_ (scope u i ((rep.owns _ _).mp eq)).2).elim

end DCH.IntervalTree.Registry.Native
