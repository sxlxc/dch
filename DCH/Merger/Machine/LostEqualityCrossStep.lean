module

public import DCH.Merger.Machine.LostEqualityWriteFace
public import DCH.Merger.Machine.LostEqualityGuardLoop

/-! An interior crossing callback has no address oracle. It receives
four shells and the two ends of the old marked list. Its output is the
shared event with both guard pointers and a fresh face for this side. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open BridgeCode.Capture
open CertificateDifference (Column Proposal)
open Cslib.Algorithms.Lean
open scoped Classical

structure Binding where
  owners : OwnerPair
  face : EndRow

def Binding.out (b : Binding) := (b.owners,b.face.addr)
def Binding.ids (b : Binding) (old : Option OwnerPair) :=
  b.face.addr::(if old.isSome then [] else b.owners.ids)

def stepLimit := resolveCost+faceCost+8

inductive CrossStep (side : Bool) (cur stop : Word) (s : Mem) (src : Shells) :
    Mem → OwnerPair × ℕ → ℕ → Prop where
  | emit {u t x o j k} (get : src.Resolve s cur stop u x o k) (face : x.Snap o side u t j) :
      CrossStep side cur stop s src t (o,j) (k+faceCost+8)

/-- Alternative marker readers share the arithmetic, native acquisition,
owner addresses and face allocation of the original callback. -/
abbrev MarkerReader := ℝ → ℝ → TimeM ℕ (Option (Option ℕ))

def ReadsEvent (pick : MarkerReader) (p : Proposal) (old : Option OwnerPair) :=
  let read_ := pick p.edges.num p.edges.denom
  read_.ret=some (old.map OwnerPair.publicId) ∧ read_.time≤391

inductive ReadStep (side : Bool) (pick : MarkerReader) (s : Mem) (src : Shells) :
    Mem → OwnerPair × ℕ → ℕ → Prop where
  | emit {u t x o j k found} (measure : src.Measured s x)
      (search : (pick x.num x.den).ret=some found)
      (acquire : x.Acquire s found u o k) (face : x.Snap o side u t j) :
      ReadStep side pick s src t (o,j) (measureCost+(pick x.num x.den).time+k+faceCost+8)

structure CrossEntry (h : Storage) (cur stop : Word) (q : Point) (p : Proposal) (old : Option OwnerPair) : Prop where
  hit : p.edges.Meets q.1
  cells : ∀i,HasPayload h (p.cells i)
  prior : ∀o∈old,o.Active h ∧ Column h (o.publicId,q.1) ∧ RefAt h o.publicId
  /-- Stability of the bounded old-window lookup under fresh allocations. -/
  walk : ∀{k ids},Allocated h k ids →
    let call := seekMarker k p.edges.num p.edges.denom stop 26 cur
    call.ret=some (old.map OwnerPair.publicId) ∧ call.time≤391

structure CrossExit (h : Storage) (side : Bool) (q : Point) (p : Proposal) (old : Option OwnerPair)
    (b : Binding) : Prop where
  active : b.owners.Active h
  column : Column h (b.owners.publicId,q.1)
  ref : RefAt h b.owners.publicId
  face : FaceFor h b.owners side p q.1 b.face
  same : ∀o∈old,b.owners=o
  new : old=none → (supportOf p).Written h b.owners.publicId

variable {h k : Storage} {ids : List ℕ} {cur stop : Word} {p : Proposal} {q : Point}
  {old : Option OwnerPair} {side : Bool} {b : Binding}

theorem lift_column {j} (al : Allocated h k ids) (c : Column h j) : Column k j := by
  obtain ⟨d,pos,num,den⟩ := c
  exact ⟨d,pos,allocated_read al num,allocated_read al den⟩

theorem lift_ref {j} (al : Allocated h k ids) (c : RefAt h j) : RefAt k j := by
  obtain ⟨v,rd⟩ := c
  exact ⟨v,allocated_read al rd⟩

theorem CrossEntry.allocated (r : CrossEntry h cur stop q p old) (al : Allocated h k ids) :
    CrossEntry k cur stop q p old :=
  ⟨r.hit,fun i => payload_lift al (r.cells i),fun o m =>
    let ⟨a,c,f⟩ := r.prior o m
    ⟨a.allocated al,lift_column al c,lift_ref al f⟩,
    fun more => r.walk (append_allocations al more)⟩

theorem CrossExit.allocated (r : CrossExit h side q p old b) (al : Allocated h k ids) :
    CrossExit k side q p old b :=
  ⟨r.active.allocated al,lift_column al r.column,lift_ref al r.ref,r.face.allocated al,r.same,
    fun eq => (r.new eq).allocated al⟩

theorem cross_step_using (s : Mem) (side : Bool) (input : CrossEntry s.heap cur stop q p old) :
    ∃t b work,CrossStep side cur stop s (shells p) t b.out work ∧ work≤stepLimit ∧
      Allocated s.heap t.heap (b.ids old) ∧ CrossExit t.heap side q p old b ∧
      ∀pick,ReadsEvent pick p old → ∃k,ReadStep side pick s (shells p) t b.out k ∧ k≤stepLimit := by
  have m := measure_support p s input.cells
  obtain ⟨found,walk⟩ := input.walk .nil
  obtain ⟨u,o,cost,run,bill,data,post⟩ :=
    Shells.resolve (cur:=cur) (stop:=stop) m old (fun a ma => (input.prior a ma).1) found walk
  obtain ⟨t,face,put,al,st⟩ := write_face u o side input.hit
  let b : Binding := ⟨o,face⟩
  have both : Allocated s.heap t.heap (b.ids old) ∧ CrossExit t.heap side q p old b := by
    cases old with
    | none =>
      obtain ⟨fresh,written⟩ := post
      obtain ⟨positive,num⟩ := p.edges.homogeneous input.hit
      obtain ⟨col,ref⟩ := written.column positive num
      exact ⟨append_allocations fresh al,data.allocated al,lift_column al col,lift_ref al ref,st,
        (fun _ h => by cases h),fun _ => written.allocated al⟩
    | some a =>
      obtain ⟨rfl,rfl⟩ := post
      obtain ⟨_,col,ref⟩ := input.prior o rfl
      exact ⟨al,data.allocated al,lift_column al col,lift_ref al ref,st,
        fun _ h => Option.some.inj h,fun h => by cases h⟩
  refine ⟨t,b,_,.emit run put,by unfold stepLimit;omega,both.1,both.2,?_⟩
  intro pick read_
  obtain ⟨prior,k,got,acq,_⟩ := run.action
  have small : k≤birthCost := by
    cases acq with
    | hit => exact (by decide : 5≤birthCost)
    | miss => exact le_rfl
  obtain rfl := Option.some.inj (found.symm.trans got)
  refine ⟨_,.emit m read_.1 acq put,?_⟩
  have time : (pick (supportOf p).num (supportOf p).den).time≤391 := read_.2
  unfold stepLimit resolveCost
  omega

theorem cross_step (s : Mem) (side : Bool) (input : CrossEntry s.heap cur stop q p old) :
    ∃t b work,CrossStep side cur stop s (shells p) t b.out work ∧ work≤stepLimit ∧
      Allocated s.heap t.heap (b.ids old) ∧ CrossExit t.heap side q p old b := by
  obtain ⟨t,b,work,run,paid,alloc,valid,_⟩ := cross_step_using s side input
  exact ⟨t,b,work,run,paid,alloc,valid⟩

end DCH.Merger.Physical.PaperReplace.EqualityIndex
