module

public import DCH.Unified.Merger.DirectLinks.Wire
public import DCH.Unified.Merger.MergerReplaceCycle.Shared
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DirectLinks
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp PhysMergerImpl
open FingerTree24Mut (Step)
open scoped Classical

open Splice MergerReplaceCycle.Shared

/-- The source list selected by the operation comes first, even when
the published address is the other occurrence. -/
structure View (d : Directory) (dir : ℕ) (I : Inputs) (loc : LocatorTable)
    (side : Bool) (h : Rows 10) (root : ℕ) (xs ys : List Site) : Prop where
  left : xs.map Site.point = I.side side
  right : ys.map Site.point = I.side (!side)
  x : Linked h xs ys
  y : Linked h ys xs
  rootRow : ∃ r, h.lookup root = some r ∧ r (Seed.field side) = front xs ∧
    r (Seed.field (!side)) = front ys
  free : root ∉ addresses (xs ++ ys)
  nd : (addresses (xs ++ ys)).Nodup
  published : ∀ q ∈ I.visible, ∃ a ∈ xs ++ ys, a.point = q ∧ a.addr = loc.locate q
  rows : ∀ a ∈ xs ++ ys, ∃ r v, h.lookup a.addr = some r ∧
    r 0 = .ptr (d.base a.point) ∧ r 2 = .ptr a.cache ∧ h.lookup a.cache = some v ∧
    v 0 = .scalar a.point.1
  tag : ∀ a ∈ xs, fieldAt h a.cache 2 = .scalar (Seed.label side).code
  otherTag : ∀ a ∈ ys, fieldAt h a.cache 2 = .scalar (Seed.label (!side)).code

variable {d : Directory} {dir phi : ℕ} {I : Inputs} {loc : LocatorTable} {side : Bool}
  {h raw : Rows 10} {root : ℕ} {xs ys : List Site}

theorem View.flip (v : View d dir I loc side h root xs ys) :
    View d dir I loc (!side) h root ys xs := by
  obtain ⟨r,l,x,y⟩ := v.rootRow
  have eq : addresses (ys ++ xs) = addresses ys ++ addresses xs := List.flatMap_append
  have nd := v.nd
  rw [addresses,List.flatMap_append] at nd
  refine ⟨v.right,by rw [Bool.not_not];exact v.left,v.y,v.x,
    ⟨r,l,y,by rw [Bool.not_not];exact x⟩,?_,by rw [eq];exact List.nodup_append_comm.mp nd,
    ?_,fun a m => v.rows a (by simpa [or_comm] using m),v.otherTag,by rw [Bool.not_not];exact v.tag⟩
  · simpa [addresses,or_comm] using v.free
  intro q m
  obtain ⟨a,k,p⟩ := v.published q m
  exact ⟨a,by simpa [or_comm] using k,p⟩

theorem DirectLocatorInv.view (rep : DirectLocatorInv d dir I loc phi h) (side : Bool) :
    ∃ root xs ys, Route h dir root ∧ View d dir I loc side h root xs ys ∧
    ∃ raw, Overlay raw h (xs ++ ys) ∧ Lane raw I side xs := by
  obtain ⟨g,xs,ys,old,o,roots,l,r,u,v,pub,_,bases,_⟩ := rep.layout
  obtain ⟨i,row,path,rd,left,right⟩ := roots.access
  have tag {ds : List Site} {b} (lane : Lane g I b ds) (sub : ds ⊆ xs ++ ys)
      (a) (m : a ∈ ds) : fieldAt h a.cache 2 = .scalar (Seed.label b).code := by
    obtain ⟨_,z,lk,_,_,t⟩ := lane.tagged a m
    exact ((o.back a (sub m)).low 2 (by decide)).2.trans ((at_read lk _).trans t)
  have rows (a) (m : a ∈ xs ++ ys) : ∃ t z, h.lookup a.addr = some t ∧
      t 0 = .ptr (d.base a.point) ∧ t 2 = .ptr a.cache ∧ h.lookup a.cache = some z ∧
      z 0 = .scalar a.point.1 := by
    have x : fieldAt g a.cache 0 = .scalar a.point.1 := by
      rcases List.mem_append.mp m with k|k
      · obtain ⟨_,_,lk,e,_⟩ := l.tagged a k
        exact (at_read lk _).trans e
      obtain ⟨_,_,lk,e,_⟩ := r.tagged a k
      exact (at_read lk _).trans e
    obtain ⟨t,z,j,k,c,y,w⟩ := o.back a m
    exact ⟨t,z,j,bases a m (resetRow t z) y,c,k,(at_read w 0).symm.trans x⟩
  have free : i ∉ addresses (xs ++ ys) := by
    intro hit
    obtain ⟨a,ma,e⟩ := List.mem_flatMap.mp hit
    obtain ⟨t,z,j,k,_,lk,x⟩ := rows a ma
    have safe : Inside h (front xs) := by
      cases xs with
      | nil => exact .inl rfl
      | cons a xs =>
        obtain ⟨_,_,m,_⟩ := rows a List.mem_cons_self
        exact .inr ⟨_,Finmap.mem_of_lookup_eq_some m,rfl⟩
    have pt : a.point ∈ I.points := by
      rcases List.mem_append.mp ma with m|m
      · exact Tie.side_in (d:=false) (l.points ▸ List.mem_map_of_mem m)
      exact Tie.side_in (d:=true) (r.points ▸ List.mem_map_of_mem m)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with e|e
    · rw [e,j] at rd
      obtain rfl := Option.some.inj rd
      rw [← left,k] at safe
      exact rep.base_disjoint.1 _ pt (by simpa [Inside] using safe)
    rw [e,lk] at rd
    obtain rfl := Option.some.inj rd
    rw [← left,x] at safe
    simp [Inside] at safe
  have view : View d dir I loc false h i xs ys :=
    ⟨l.points,r.points,u,v,⟨row,rd,left,right⟩,free,o.unique,pub,rows,
      tag l (List.subset_append_left ..),tag r (List.subset_append_right ..)⟩
  cases side
  · exact ⟨i,xs,ys,path,view,g,o,l⟩
  have flip := view.flip
  refine ⟨i,ys,xs,path,flip,g,⟨o.keys,flip.nd,fun _ m => o.back _ (by simpa [or_comm] using m),
    fun _ m => o.outside _ (by simpa [addresses,or_comm] using m),
    fun _ m => o.safe _ (by simpa [or_comm] using m)⟩,r⟩

end DCH.Unified.Merger.DirectLinks
