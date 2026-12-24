module

public import DCH.Unified.Merger.MergerInit.Graph
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

/-- The credit ledger uses original coordinates, excluding the padding. -/
def selectedPoints (I : Inputs) := I.points.filter fun q =>
  ∃ side, q ∈ I.side side ∧ ∀ᶠ t in levels,
    let J := evaluated t I
    ∃ b, (initialReal (J.side side) (J.side (!side))).1 = some b ∧
      (TaggedPoint.mk q (Seed.label side)).eval t ∈ b.selections.map Selected.origin

def initPotential (I : Inputs) := credit I (selectedPoints I) 0

theorem initPotential_le (I : Inputs) : initPotential I ≤ (I.left.length+I.right.length)*4 :=
  credit_le I _ 0

def DirectionSpec (I : Inputs) (d : Bool) (t : Params) :=
  let J := evaluated t I
  Aligned I d t ∧ Init.Matches t (J.side d) (J.side (!d)) (initialBands I d) ∧
    ∃ V, (initializeSelected (J.side d) (J.side (!d))).1 = some V ∧
      List.Forall₂ (Agrees I.points t) (Packed.selected I d) V

theorem direction_spec {I : Inputs} (leg : I.Legal) (d : Bool) :
    ∀ᶠ t in levels, DirectionSpec I d t := by
  filter_upwards [events_correct leg d,(initialBands_spec leg d).2,Packed.selected_spec leg d]
    with t gates bands sel
  exact ⟨⟨gates,gates.windows⟩,bands,sel⟩

theorem guards_empty (I : Inputs) (d : Bool) :
    (Init.batch (source I (!d)) (initialBands I d)).result = ([],cuts I d) := by
  simp [Init.batch,Renew.initial,Renew.Window.result,symCreate,symGuardScan,cuts]

/-- The original core and padded chains are retained. The updated header
points at the linked records, cuts and shared coordinate list. Guard slots start empty. -/
structure FullMergerState (d : Directory) (root : ℕ) (I : Inputs) (loc : LocatorTable)
    (owned : Rows 10) : Prop where
  legal : I.Legal
  layout : Layout d root I loc owned
  published : ∃ base extra old h, Sources d root I loc base ∧ base.Disjoint extra ∧
    base.lookup root = some old ∧ Native.Data I h extra ∧
    owned = (base ∪ extra).insert root (Init.set old h) ∧
    owned.lookup root = some (Init.set old h) ∧ Native.Data I (Init.set old h) extra
  geometry : Family.Geometry I
  directions : ∀ side, ∀ᶠ t in levels, DirectionSpec I side t
  valid_loc : loc.Valid I
  base_disjoint : (∀ p ∈ I.points, d.base p ∉ owned.keys) ∧ Set.InjOn d.base (↑I.points : Set Point)
  locator_base : ∀ p ∈ I.visible, ∃ row, owned.lookup (loc.locate p) = some row ∧
    row 0 = .ptr (d.base p)
  closed_ptrs : ∀ i row, owned.lookup i = some row →
    ∀ f : Fin 10, ∀ addr, row f = .ptr addr →
      addr ∈ owned.keys ∨ ∃ p ∈ I.points, addr = d.base p
  live_space : owned.keys.card ≤ 1024*(1+I.left.length+I.right.length)
  lower : 1+I.left.length+I.right.length ≤ owned.keys.card

private theorem cancel {a b f : Rows 10} (x : a.Disjoint f) (y : b.Disjoint f)
    (e : a ∪ f = b ∪ f) : a = b := by
  apply Finmap.ext_lookup
  intro i
  by_cases m : i ∈ f
  · rw [Finmap.lookup_eq_none.mpr (rows_disjoint_comm x _ m),
      Finmap.lookup_eq_none.mpr (rows_disjoint_comm y _ m)]
  rw [rows_union_comm x,rows_union_comm y] at e
  rw [← Finmap.lookup_union_right (s₂:=a) m,e,Finmap.lookup_union_right m]

theorem publish_runs {d : Directory} {I : Inputs} {root : ℕ} {loc : LocatorTable}
    {base extra frame : Rows 10} {s : Mem} (leg : I.Legal)
    (src : Sources d root I loc base) (g : Family.Geometry I)
    (data : Native.Data I (Init.heads s) extra) (sep : base.Disjoint extra)
    (heap : s.heap = base ∪ extra ∪ frame) (df : (base ∪ extra).Disjoint frame)
    (ptr : s.reg 9 = .ptr root) (dir : DirStored10 d frame I.points)
    :
    ∃ t owned, (Init.attach.toRoutine 8).Runs s t 13 s.size ∧ t.reg = s.reg ∧
      t.heap = owned ∪ frame ∧ owned.Disjoint frame ∧ FullMergerState d root I loc owned := by
  obtain ⟨t,o,run,r,h,dis,layout,_,size⟩ :=
    Init.publishBands_runs src data.blocks sep heap df ptr
  obtain ⟨old,lk,_⟩ := Init.extend src data.blocks sep
  have m : root ∈ base := Finmap.mem_of_lookup_eq_some lk
  have u : root ∈ base ∪ extra := Finmap.mem_union.mpr (.inl m)
  have rd : s.heap.lookup root = some old := by
    rw [heap,Finmap.lookup_union_left u,Finmap.lookup_union_left m,lk]
  have eq := Header.sameHeap run (Init.attach_runs ptr rd)
  change t.heap = s.heap.insert root (Init.set old (Init.heads s)) at eq
  rw [h,heap,rows_insert_union (df _ u)] at eq
  have own := cancel dis (rows_disjoint_insert_left df (df _ u)) eq
  have le := data.size
  refine ⟨t,o,run,r,h,dis,leg,layout,⟨base,extra,old,_,src,sep,lk,data,own,?_,data.set old⟩,
    g,direction_spec leg,src.valid_loc,⟨?_,dir.2⟩,?_,?_,by omega,by omega⟩
  · rw [own,Finmap.lookup_insert]
  · intro p mem
    obtain ⟨row,l,_⟩ := dir.1 p mem
    exact fun z => dis _ (Finmap.mem_keys.mp z) (Finmap.mem_of_lookup_eq_some l)
  · rw [own];exact Init.attached_locators src lk
  rw [own]
  exact Init.attached_closed src lk data.blocks
    (fun i row l f j x => .inl (Finset.mem_union_right _ (data.safe i row l f j x)))

end DCH.Unified.Merger.MergerInit
