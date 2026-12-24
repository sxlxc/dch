module

public import DCH.Parametric.RegistryBirth
import Mathlib.Tactic

/-! A new descriptor and its three lanes occupy four fresh physical rows.
The representation records the exact heap footprint during allocation. -/
@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Registry.Native
open PointerMachine HeapFrame Incidence
open scoped Classical

abbrev Links := List (Lane × ℕ)
def addresses (d : ℕ) (ls : Links) := d::ls.map Prod.snd

structure Built (base h : Rows 6) (origin : ℕ) (x y tag : Word) (d : ℕ) (ls : Links) : Prop where
  distinct : (addresses d ls).Nodup
  unused : ∀i∈addresses d ls,i∉base.keys
  keys : h.keys=base.keys ∪ (addresses d ls).toFinset
  unchanged : ∀i∈base.keys,h.lookup i=base.lookup i
  header : ∃row,h.lookup d=some row ∧ row 3=.ptr origin ∧ row 4=x ∧ row 5=y ∧
    ∀k a,(k,a)∈ls → row k.slot=.ptr a
  links : ∀k a,(k,a)∈ls → h.lookup a=some (blankLink a d tag)

theorem Built.empty (h : Rows 6) (origin : ℕ) (x y tag : Word) :
    Built h (h.insert (fresh h) (descRow origin x y)) origin x y tag (fresh h) [] := by
  refine ⟨by simp [addresses],by simpa [addresses] using fresh_free h,by simp [addresses,addKey],?_,
    ⟨_,Finmap.lookup_insert _,rfl,rfl,rfl,by simp⟩,by simp⟩
  intro i hi;exact Finmap.lookup_insert_of_ne _ (fun eq => fresh_free _ (eq ▸ hi))

theorem Lane.slot_inj : Function.Injective Lane.slot := by intro a b;cases a <;> cases b <;> decide +revert

theorem Built.cons {base h origin x y tag d ls} (b : Built base h origin x y tag d ls) {k row}
    (rd : h.lookup d=some row) (new_ : k∉ls.map Prod.fst) :
    let a := fresh h
    Built base ((h.insert a (blankLink a d tag)).insert d (Function.update row k.slot (.ptr a)))
      origin x y tag d ((k,a)::ls) := by
  let a := fresh h
  have room := fresh_free h
  have present (i) (hi : i∈addresses d ls) : i∈h.keys := b.keys ▸ Finset.mem_union_right _ (List.mem_toFinset.mpr hi)
  have outside : a∉addresses d ls := fun hi => room (present _ hi)
  have neq : a≠d := fun eq => outside (eq ▸ List.mem_cons_self)
  have dmem : d∈h.keys := Finmap.mem_of_lookup_eq_some rd
  have foreign : a∉base.keys := fun hi => room (b.keys ▸ Finset.mem_union_left _ hi)
  have keep {i} (neD : i≠d) (neA : i≠a) :
      ((h.insert a (blankLink a d tag)).insert d (Function.update row k.slot (.ptr a))).lookup i=h.lookup i :=
    (Finmap.lookup_insert_of_ne _ neD).trans (Finmap.lookup_insert_of_ne _ neA)
  have split := List.nodup_cons.mp b.distinct
  obtain ⟨header,lk,back,x_,y_,slots⟩ := b.header
  cases Option.some.inj (lk.symm.trans rd)
  refine ⟨?_,?_,?_,?_,⟨_,Finmap.lookup_insert _,?_,?_,?_,?_⟩,?_⟩
  · exact List.nodup_cons.mpr ⟨by change d∉a::ls.map Prod.snd;simpa only [List.mem_cons,not_or] using And.intro neq.symm split.1,List.nodup_cons.mpr ⟨fun hi => outside (.tail _ hi),split.2⟩⟩
  · intro i hi
    rcases List.mem_cons.mp hi with eq|tail
    · exact b.unused _ (List.mem_cons.mpr (.inl eq))
    · rcases List.mem_cons.mp tail with rfl|rest
      · exact foreign
      · exact b.unused _ (.tail _ rest)
  · rw [addKey,addKey,b.keys];ext j;simp [addresses];tauto
  · intro i hi
    exact (keep (fun eq => b.unused d List.mem_cons_self (eq ▸ hi)) (fun eq => foreign (eq ▸ hi))).trans (b.unchanged i hi)
  · cases k <;> exact back
  · cases k <;> exact x_
  · cases k <;> exact y_
  · intro k' j hj;rcases List.mem_cons.mp hj with eq|old
    · cases eq;exact Function.update_self ..
    · have ne : k'≠k := fun eq => new_ (eq ▸ List.mem_map_of_mem (f:=Prod.fst) old)
      exact (Function.update_of_ne (Lane.slot_inj.ne ne) ..).trans (slots _ _ old)
  · intro k' j hj;rcases List.mem_cons.mp hj with eq|old
    · cases eq;exact (Finmap.lookup_insert_of_ne _ neq).trans (Finmap.lookup_insert _)
    · have inside := List.mem_map_of_mem (f:=Prod.snd) old
      exact (keep (fun eq => split.1 (eq ▸ inside)) (fun eq => outside (.tail _ (eq ▸ inside)))).trans (b.links _ _ old)

end DCH.IntervalTree.Registry.Native
