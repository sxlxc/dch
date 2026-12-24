module

public import DCH.Merger.Machine.HandleStart
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic

/-! Public addresses chosen by Create in a shared heap. The permutation
only identifies names in two representations. No pointer table is scanned
by a call. Create publishes the native handles immediately. The first Replace
also pays the full cost of initializing the internal certificate structure and
of the first search through previously unseen source vertices.
If the extractor is discarded before that call, this credit is released. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.Handle
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment
open scoped Classical

variable {σ : Type} {op : Operations σ} {rep : σ → Inputs → LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {I J : Inputs} {loc : LocatorTable} {p : Point} {d : Bool} {L : List Point}
  {m : Memory} {dir l r : ℕ} {A B : List Cell} {entries : List Item}

/-- The inputs and address bijection are ghost data. They interpret the
same abstract links under the names chosen by the physical allocator. -/
structure State (σ : Type) where
  core : σ
  input : Inputs
  names : Equiv.Perm ℕ
  reserve : ℕ

def potential (φ : σ → ℕ) (s : State σ) := φ s.core+s.reserve

def readAt (op : Operations σ) (s : State σ) (i : ℕ) :=
  op.read s.core (s.names.symm i)

def Rep (op : Operations σ) (rep : σ → Inputs → LocatorTable → Prop)
    (s : State σ) (I : Inputs) (loc : LocatorTable) : Prop :=
  s.input=I ∧ loc.deref=readAt op s ∧
    ∃ raw,rep s.core I raw ∧ ∀q∈I.visible,loc.locate q=s.names (raw.locate q)

/-- At most one full pass over old source vertices is funded at creation.
Subsequent updates receive no fresh copy of this reserve. -/
def firstPass (I : Inputs) := 300*(1+I.left.length+I.right.length)

def charge (I : Inputs) := 4*(1+I.left.length+I.right.length)

def make (I : Inputs) (r : CallResult σ) (π : Equiv.Perm ℕ) (time peak reserve : ℕ) :
    CallResult (State σ) :=
  ⟨⟨r.state,I,π,reserve⟩,r.output.map π,time,r.peak+peak⟩

/-- An address used by a surviving visible vertex must stay fixed.
Newly published vertices may use the names of newly allocated rows. -/
def Kept (op : Operations σ) (s : State σ) (J : Inputs) (π : Equiv.Perm ℕ) : Prop :=
  ∀i q,op.read s.core i=some q → q∈s.input.visible → q∈J.visible → π i=s.names i

def ops (op : Operations σ) : Operations (State σ) where
  read := readAt op
  space s := op.space s.core+charge s.input
  create A B result := ∃ (r : CallResult σ) (π : Equiv.Perm ℕ) (g : Point → ℕ) (time peak : ℕ),op.create A B r ∧ Started ⟨A,B⟩ g time peak ∧
    r.output.map π=(Inputs.mk A B).visible.map g ∧ result=make ⟨A,B⟩ r π time peak (r.time+firstPass ⟨A,B⟩)
  replace s d i L result := ∃p r π,readAt op s i=some p ∧
    op.replace s.core d (s.names.symm i) L r ∧ Kept op s (s.input.replace d p L) π ∧
    result=make (s.input.replace d p L) r π (r.time+s.reserve) (charge s.input+4*L.length) 0

theorem lookup {s : State σ} (spec : Spec op rep φ C) (represented : Rep op rep s I loc)
    (vis : p∈I.visible) : readAt op s (loc.locate p)=some p := by
  obtain ⟨_,_,raw,h,match_⟩ := represented
  rw [readAt,match_ p vis,Equiv.symm_apply_apply]
  exact (spec.locators _ _ _ h).2 p vis

theorem realize (spec : Spec op rep φ C) (legal : I.Legal) {g time peak}
    (ready : Started I g time peak) (good : Set.InjOn g {p | p∈I.visible}) :
    ∃ans,(ops op).create I.left I.right ans ∧ ans.output=I.visible.map g ∧
      ans.time=time ∧ peak≤ans.peak ∧ Rep op rep ans.state I ⟨g,(ops op).read ans.state⟩ := by
  obtain ⟨r,run⟩ := spec.create_total I legal
  obtain ⟨raw,h,out,_⟩ := spec.create_correct I legal r run
  obtain ⟨π,agree⟩ := align raw (spec.locators _ _ _ h).1 good
  have names : r.output.map π=I.visible.map g := by
    rw [out,List.map_map]; exact List.map_congr_left agree
  exact ⟨make I r π time peak (r.time+firstPass I),⟨r,π,g,time,peak,run,ready,names,rfl⟩,names,
    rfl,Nat.le_add_left ..,rfl,rfl,raw,h,fun p vis => (agree p vis).symm⟩

end DCH.Merger.Physical.Handle
