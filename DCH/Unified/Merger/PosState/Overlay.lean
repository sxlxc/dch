module

public import DCH.Unified.Merger.PosState.Nodes
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PosState
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine DirectLinks
open FingerTree24Mut (Step)
open scoped Classical

namespace Reverse

def word (on : Bool) (a : Site) : Word := if on then .ptr a.addr else .nil

structure Change (on : Bool) (xs : List Site) (h g : Rows 10) : Prop where
  write : ∀ a ∈ xs, ∃ r, h.lookup a.node = some r ∧
    g.lookup a.node = some (Function.update r 7 (word on a))
  other : ∀ i, i ∉ xs.map Site.node → g.lookup i = h.lookup i

variable {xs ys : List Site} {h g f : Rows 10} {on : Bool} {i : ℕ}

theorem build (nd : (xs.map Site.node).Nodup)
    (mem : ∀ a ∈ xs, a.node ∈ h) : ∃ g, Change true xs h g := by
  induction xs with
  | nil => exact ⟨h,by intro a m; contradiction,fun _ _ => rfl⟩
  | cons a xs ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    obtain ⟨g,c⟩ := ih nd.2 (fun _ m => mem _ (.tail _ m))
    obtain ⟨r,lk⟩ := Finmap.mem_iff.mp (mem a List.mem_cons_self)
    refine ⟨g.insert a.node (Function.update r 7 (word true a)),?_,?_⟩
    · intro b m
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨_,lk,Finmap.lookup_insert _⟩
      obtain ⟨v,l,k⟩ := c.write b m
      exact ⟨_,l,(Finmap.lookup_insert_of_ne _ (fun (e : b.node = a.node) => nd.1
        (e ▸ List.mem_map_of_mem m))).trans k⟩
    intro i n
    simp only [List.map_cons,List.mem_cons,not_or] at n
    exact (Finmap.lookup_insert_of_ne _ n.1).trans (c.other i n.2)

theorem Change.keys (c : Change on xs h g) : g.keys = h.keys := by
  ext i
  rw [Finmap.mem_keys,Finmap.mem_keys]
  by_cases m : i ∈ xs.map Site.node
  · obtain ⟨a,ma,rfl⟩ := List.mem_map.mp m
    obtain ⟨_,u,v⟩ := c.write a ma
    exact iff_of_true (Finmap.mem_of_lookup_eq_some v) (Finmap.mem_of_lookup_eq_some u)
  simp only [Finmap.mem_iff,c.other i m]

theorem Change.undo (c : Change true xs h g)
    (clean : ∀ a ∈ xs, ∃ r, h.lookup a.node = some r ∧ r 7 = .nil) :
    Change false xs g h := by
  refine ⟨?_,fun i n => (c.other i n).symm⟩
  intro a ma
  obtain ⟨r,u,v⟩ := c.write a ma
  obtain ⟨s,k,z⟩ := clean a ma
  obtain rfl := Option.some.inj (k.symm.trans u)
  exact ⟨_,v,by rw [u,Function.update_idem,show word false a = s 7 from z.symm,
    Function.update_eq_self]⟩

def Route (h : Rows 10) : List Site → Prop
  | [] => True
  | a::as => (∃ r, h.lookup a.addr = some r ∧ r 1 = front as ∧ r 5 = .ptr a.node) ∧ Route h as

theorem Route.move (p : Route h xs)
    (same : ∀ a ∈ xs, ∀ r, h.lookup a.addr = some r → g.lookup a.addr = some r) :
    Route g xs := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    obtain ⟨⟨r,l,z⟩,tl⟩ := p
    exact ⟨⟨r,same _ List.mem_cons_self _ l,z⟩,ih tl (fun _ m => same _ (.tail _ m))⟩

theorem route_of_dll {w : Word} (path : DLL h 3 1 w (xs.map Site.addr))
    (node : ∀ a ∈ xs, fieldAt h a.addr 5 = .ptr a.node) : Route h xs := by
  induction xs generalizing w with
  | nil => trivial
  | cons a xs ih =>
    obtain ⟨_,n,t⟩ := path
    refine ⟨?_,ih t (fun _ m => node _ (.tail _ m))⟩
    have e := node a List.mem_cons_self
    cases l : h.lookup a.addr with
    | none => simp [fieldAt,l] at e
    | some r =>
      rw [at_read l] at n e
      exact ⟨r,rfl,n.trans (by cases xs <;> rfl),e⟩

end Reverse

end DCH.Unified.Merger.PosState
