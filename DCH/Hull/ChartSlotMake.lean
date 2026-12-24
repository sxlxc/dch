module

public import DCH.Hull.ChartSlotRoot
import Mathlib.Tactic

/-! A singleton at either tagged bootstrap level. The six rows
are part of a private release list. The caller's root, free stack,
level, selected slot and rank arena registers are preserved. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
open PointerMachine HeapFrame JoinDelete.Physical
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {m k frame : Rows 6} {H : Rows 9} {mate : ℕ → ℕ}
  {p : Point} {s t : Work} {root base occ : ℕ}

structure Made (s t : Work) (m k : Rows 6) (p : Point) (root base occ : ℕ) : Prop where
  handle : t.reg 2=.ptr root
  locator : t.reg 3=.ptr base
  first : t.reg 4=.ptr occ
  held : ∀i∈([5,8,10,12,13,14] : List Reg),t.reg i=s.reg i
  release : Release k (t.reg 15)
  count : k.keys.card=m.keys.card+6
  grows : ∀{H mate},Packed H m mate →
    ∃K next,Grown H K mate next m k ∧ Singleton.Ready K root base occ p

theorem singleton_runs (s : Work) (p : Point) (x : s.reg 0=.scalar p.1)
    (y : s.reg 1=.scalar p.2) (eq : s.heap=m ∪ frame) (dis : m.Disjoint frame)
    (release : Release m (s.reg 15)) :
    ∃t k root base occ,singleton.Runs s t 112 (s.size+6) ∧ t.heap=k ∪ frame ∧ k.Disjoint frame ∧
      Made s t m k p root base occ := by
  obtain ⟨u,w,name,alloc,heap,away,ready⟩ :=
    reserve_runs places s (by decide) (by decide) eq dis release
  obtain ⟨k,fill_,edit,data⟩ := fill_runs p ready heap x y
  have full := Routine.seq_runs 0 alloc fill_
  let t : Work := ⟨finalRegs u,k ∪ frame⟩
  have keep : ∀i∈m,k.lookup i=m.lookup i := by
    intro i hi
    refine (edit.outside i ?_).trans (ready.keep _ hi)
    intro hit
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hit
    exact ready.fresh _ hr hi
  have count_ : k.keys.card=m.keys.card+6 := edit.keys ▸ ready.space
  refine ⟨t,k,name 2,name 3,name 4,
    full.mono le_rfl (max_le le_rfl alloc.output_size),rfl,edit.away away,
    ready.output _ (by decide),ready.output _ (by decide),ready.output _ (by decide),?_,
    edit.keep ready.release,count_,?_⟩
  · intro i hi
    have off : i∉places ∧ i≠15 ∧ i≠11 ∧ i≠0 := by
      revert hi;fin_cases i <;> decide
    obtain ⟨a,b,c,d⟩ := off
    exact (Function.update_of_ne d ..).trans
      ((Function.update_of_ne c ..).trans (ready.held _ a b))
  · intro data_ mate_ old
    exact data.pack old keep count_ ready.fresh ready.unique

theorem Made.linked (made : Made s t m k p root base occ) (hs : Merger.Spec ops rep φ C) :
    Linked k ((Kinetic.BlockState.primary hs).singleton p).ret (t.reg 2) := by
  obtain ⟨K,next,growth,ready⟩ := made.grows (Packed.empty m)
  rw [made.handle]
  exact ⟨K,next,Singleton.directory root base occ,growth.data,⟨rootOf hs ready rfl⟩⟩

theorem singleton_cost (hs : Merger.Spec ops rep φ C) (p : Point) :
    112≤4*((Kinetic.BlockState.primary hs).singleton p).time := by
  change 112≤4*32
  decide

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
