module

public import DCH.Merger.Machine.LostEqualityNewEvent

/-! Recover the public operands, the homogeneous column, the null
link and both idle guard rows from the three actual allocations. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open BridgeCode.Capture
open CertificateDifference (Column Proposal)
open scoped Classical

def OwnerPair.ids (o : OwnerPair) := [o.publicId,o.first,o.second]

structure OwnerPair.Active (o : OwnerPair) (h : Storage) : Prop where
  stored : o.Stored h
  clear : ∀side,read h (o.cell side) 0=some .nil

structure Support.Written (x : Support) (h : Storage) (id : ℕ) : Prop where
  a : read h id 2=some (.ptr x.a)
  b : read h id 3=some (.ptr x.b)
  c : read h id 5=some (.ptr x.c)
  d : read h id 6=some (.ptr x.d)
  num : read h id 0=some (.scalar x.num)
  den : read h id 7=some (.scalar x.den)
  next : read h id 1=some .nil

variable {h k : Storage} {ids : List ℕ} {o : OwnerPair} {x : Support}

theorem OwnerPair.Active.allocated (p : o.Active h) (al : Allocated h k ids) : o.Active k :=
  ⟨⟨allocated_read al p.stored.root,allocated_read al p.stored.second,
    base_live al p.stored.live,p.stored.distinct⟩,fun g => allocated_read al (p.clear g)⟩

theorem Support.Written.allocated {j} (w : x.Written h j) (al : Allocated h k ids) : x.Written k j :=
  ⟨allocated_read al w.a,allocated_read al w.b,allocated_read al w.c,allocated_read al w.d,
    allocated_read al w.num,allocated_read al w.den,allocated_read al w.next⟩

theorem Support.Written.column {j} (w : x.Written h j) {r} (pos : 0<x.den) (id : x.num=r*x.den) :
    Column h (j,r) ∧ RefAt h j := by
  refine ⟨⟨x.den,pos,?_,w.den⟩,none,w.next⟩
  change read h j 0=some (.scalar (r*x.den))
  rw [←id]
  exact w.num

theorem new_event_writes (s : Mem) (x : Support) :
    ∃ (t : Mem) (o : OwnerPair),newEvent.Runs (x.load s) t 24 (s.size+3) ∧
      Allocated s.heap t.heap o.ids ∧ o.Active t.heap ∧ x.Written t.heap o.publicId ∧
      t.reg 73=.ptr o.publicId ∧ t.reg 74=.ptr o.first ∧ t.reg 76=.ptr o.second := by
  let a := x.load s
  let u := allocation a 76
  let v := withFirst u
  let t := withEvent v
  let o : OwnerPair := ⟨fresh v,fresh u,fresh a⟩
  obtain ⟨run,al⟩ := new_event a
  have one : Allocated u.heap v.heap [fresh u] := .push .nil _ (ownerLink (u.reg 76)) (fresh_unused u)
  have two : Allocated v.heap t.heap [fresh v] := .push .nil _
    (eventData (v.reg 40) (v.reg 41) (v.reg 42) (v.reg 43) (v.reg 44) (v.reg 45) (v.reg 74)) (fresh_unused v)
  have sub (i) : read u.heap (fresh a) i=some .nil := by simp [u,allocation,FingerTree.Code.read]
  have prev (i) : read v.heap (fresh u) i=some (ownerLink (u.reg 76) i) := by
    simp [v,withFirst,FingerTree.Code.read]
  have now (i) : read t.heap (fresh v) i=some
      (eventData (v.reg 40) (v.reg 41) (v.reg 42) (v.reg 43) (v.reg 44) (v.reg 45) (v.reg 74) i) := by
    simp [t,withEvent,FingerTree.Code.read]
  have alive : fresh a∈u.heap.keys := Retained.read_live (sub 0)
  have ne : fresh u≠fresh a := fun eq => fresh_unused u (eq.symm ▸ alive)
  refine ⟨t,o,run,al,⟨⟨now 8,allocated_read two (prev 3),base_live two (base_live one alive),ne⟩,?_⟩,
    ⟨now 2,now 3,now 5,now 6,now 0,now 7,now 1⟩,rfl,rfl,rfl⟩
  intro g
  cases g
  · exact allocated_read two (prev 0)
  · exact allocated_read two (allocated_read one (sub 0))

end DCH.Merger.Physical.PaperReplace.EqualityIndex
