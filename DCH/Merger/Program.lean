module

public import DCH.Merger.Interface
public import DCH.Machine
import Mathlib.Tactic

/-! # Pointer-machine calling convention for paper Theorem 4

Numbered registers and fields below are fixed by one finite program. An
input list transports base-record addresses, and a result list transports
locator addresses. The caller consumes and releases the result-list cells.
The locator and its named base record survive until a subsequent deletion.
-/

@[expose] public section

noncomputable section

namespace DCH.Merger

open PointerMachine

structure Program where
  machine : PointerMachine
  createLabel : Fin machine.labels
  replaceLeft : Fin machine.labels
  replaceRight : Fin machine.labels
  /-- Ports for two arguments and for the output head. -/
  port : Fin 3 ↪ Fin machine.registers
  /-- Record fields 0 and 1 carry a pair of words. List cells store data and
  next, while base cells store real abscissa and ordinate. A locator's first
  word points to its current base record. -/
  field : Fin 2 ↪ Fin machine.fields

abbrev Heap (P : Program) := Finmap (fun _ : ℕ => P.machine.Record)

def Program.pointAt (P : Program) (s : P.machine.State) (addr : ℕ) : Option Point := do
  let record ← s.heap.lookup addr
  let .scalar x := record (P.field 0) | none
  let .scalar y := record (P.field 1) | none
  pure (x,y)

def Program.baseOf (P : Program) (s : P.machine.State) (addr : ℕ) : Option ℕ := do
  let record ← s.heap.lookup addr
  let .ptr base := record (P.field 0) | none
  pure base

def Program.read (P : Program) (s : P.machine.State) (loc : ℕ) : Option Point :=
  (P.baseOf s loc).bind (P.pointAt s)

/-- The pointer and payload lists are in traversal order. Recursion stops only
at a null pointer, thus the cells of a successful traversal are acyclic. -/
inductive Nodes (P : Program) (heap : Heap P) : Word → List ℕ → List ℕ → Prop
  | nil : Nodes P heap .nil [] []
  | cons {n a : ℕ} {record : P.machine.Record} {ns as : List ℕ} :
      heap.lookup n = some record → record (P.field 0) = .ptr a →
      Nodes P heap (record (P.field 1)) ns as →
      Nodes P heap (.ptr n) (n::ns) (a::as)

def Program.blank (P : Program) : P.machine.State :=
  ⟨P.createLabel,fun _ => .nil,∅⟩

/-- Encode only the stated two words in new interface records. Surplus fields
start null, so the heap cannot contain a hidden oracle supplied by the caller. -/
def Program.pair (P : Program) (x y : Word) : P.machine.Record :=
  Function.update (Function.update (fun _ => .nil) (P.field 0) x) (P.field 1) y

def Program.allocPair (P : Program) (s : P.machine.State) (x y : Word) :
    P.machine.State × Word :=
  ({s with heap := s.heap.insert s.fresh (P.pair x y)}, .ptr s.fresh)

/-- The allocation log is ghost data giving the identities of the caller's
base records. The program receives only the allocated heap and list head. -/
structure Packet (P : Program) where
  state : P.machine.State
  head : Word
  bases : List (Point × ℕ)

/-- Each supplied occurrence either names an existing caller base or brings a
fresh one. List links are always fresh. The admissibility conditions below
restrict reused addresses to input bases at the given coordinate. -/
def Program.marshalUsing (P : Program) (s : P.machine.State) (reuse : Point → Option ℕ) :
    List Point → Packet P
  | [] => ⟨s,.nil,[]⟩
  | p::tail =>
    let pack := P.marshalUsing s reuse tail
    let (s',base) := match reuse p with
      | some base => (pack.state,base)
      | none => ((P.allocPair pack.state (.scalar p.1) (.scalar p.2)).1,pack.state.fresh)
    let (s'',head) := P.allocPair s' (.ptr base) pack.head
    ⟨s'',head,(p,base)::pack.bases⟩

def Program.marshal (P : Program) (s : P.machine.State) (L : List Point) : Packet P :=
  P.marshalUsing s (fun _ => none) L

@[simp] theorem Program.marshalUsing_points (P : Program) (s : P.machine.State)
    (reuse : Point → Option ℕ) (L : List Point) :
    (P.marshalUsing s reuse L).bases.map Prod.fst = L := by
  induction L <;> simp_all [marshalUsing]

@[simp] theorem Program.marshal_points (P : Program) (s : P.machine.State) (L : List Point) :
    (P.marshal s L).bases.map Prod.fst = L := P.marshalUsing_points s _ L

def Program.start (P : Program) (s : P.machine.State) (lbl : Fin P.machine.labels) (x y : Word) :
    P.machine.State :=
  {s with pc := lbl, reg := Function.update (Function.update s.reg (P.port 0) x) (P.port 1) y}

def Program.startCreate (P : Program) (A B : List Point) : P.machine.State :=
  let a := P.marshal P.blank A
  let b := P.marshal a.state B
  P.start b.state P.createLabel a.head b.head

def Program.startReplace (P : Program) (s : P.machine.State) (right : Bool) (addr : ℕ)
    (L : List Point) : P.machine.State :=
  let pack := P.marshal s L
  P.start pack.state (if right then P.replaceRight else P.replaceLeft) (.ptr addr) pack.head

/-- Reading and releasing the transferred output list does not allow other
heap mutations. The returned state retains the merger registers. -/
def Program.finishes (P : Program) (last : P.machine.State)
    (r : CallResult P.machine.State) : Prop :=
  ∃ ns : List ℕ, Nodes P last.heap (last.reg (P.port 2)) ns r.output ∧
    ns.Nodup ∧ r.state = {last with heap := ns.foldl (fun h a => h.erase a) last.heap}

def Program.evaluates (P : Program) (initial : P.machine.State)
    (r : CallResult P.machine.State) : Prop :=
  ∃ last, ∃ call : P.machine.Call initial last,
    P.finishes last r ∧ r.time = call.time ∧ r.peak = call.space

def Program.operations (P : Program) : Operations P.machine.State where
  create A B := P.evaluates (P.startCreate A B)
  replace s right addr L := P.evaluates (P.startReplace s right addr L)
  space s := s.heap.keys.card
  read := P.read

/-- Allocations are indexed by side. Equal coordinates can have the same
caller address or two distinct addresses. Values outside the side are unused. -/
abbrev Bases := Bool → Point → ℕ

def Bases.owns (bases : Bases) (I : Inputs) (p : Point) (addr : ℕ) : Prop :=
  ∃ d, p ∈ I.side d ∧ bases d p = addr

/-- The surviving side retains its original address. On the replaced side
the invocation determines the new address even if it reinserts the same point. -/
def Bases.update (old next : Bases) (I : Inputs) (d : Bool) (p : Point)
    (inserted : List (Point × ℕ)) : Prop :=
  (∀ e q, q ∈ I.side e → (e ≠ d ∨ q ≠ p) → next e q = old e q) ∧
  (∀ q addr, (q,addr) ∈ inserted → next d q = addr)

/-- Postconditions quantify over every machine evaluation. The union locator
stays stable while its coordinate survives. It dereferences to a current
owner, so it can switch bases if its representative occurrence is replaced.
A surviving representative keeps its address through the update. -/
structure BaseIdentity (P : Program)
    (rep : P.machine.State → Inputs → LocatorTable → Bases → Prop)
    (potential : P.machine.State → ℕ) (C : ℕ) : Prop where
  valid : ∀ s I loc bases, rep s I loc bases → loc.Valid I
  stored : ∀ s I loc bases, rep s I loc bases → ∀ d p, p ∈ I.side d →
    P.pointAt s (bases d p) = some p
  deref : ∀ s I loc bases, rep s I loc bases → ∀ p ∈ I.visible,
    ∃ addr, bases.owns I p addr ∧ P.baseOf s (loc.locate p) = some addr
  live : ∀ s I loc bases, rep s I loc bases → s.heap.keys.card ≤ C*(1+I.left.length+I.right.length)
  create : ∀ (I : Inputs), I.Legal → ∀ reuse : Point → Option ℕ,
    let a := P.marshal P.blank I.left
    let b := P.marshalUsing a.state reuse I.right
    let start := P.start b.state P.createLabel a.head b.head
    (∀ q ∈ I.right, ∀ addr, reuse q = some addr → (q,addr) ∈ a.bases) →
    (∃ r, P.evaluates start r) ∧ ∀ r, P.evaluates start r →
      ∃ loc bases, rep r.state I loc bases ∧
        (∀ q addr, (q,addr) ∈ a.bases → bases false q = addr) ∧
        (∀ q addr, (q,addr) ∈ b.bases → bases true q = addr) ∧
        r.output = I.visible.map loc.locate ∧
        r.time + potential r.state ≤ C*(1+I.left.length+I.right.length) ∧
        r.peak ≤ C*(1+I.left.length+I.right.length)
  replace : ∀ s I loc bases, rep s I loc bases → ∀ d p L, LegalReplace I d p L →
    ∀ reuse : Point → Option ℕ,
    let pack := P.marshalUsing s reuse L
    let start := P.start pack.state (if d then P.replaceRight else P.replaceLeft)
      (.ptr (loc.locate p)) pack.head
    let I' := I.replace d p L
    (∀ q ∈ L, ∀ addr, reuse q = some addr → bases.owns I q addr) →
    (∃ r, P.evaluates start r) ∧ ∀ r, P.evaluates start r →
      ∃ loc' bases', rep r.state I' loc' bases' ∧
        bases.update bases' I d p pack.bases ∧
        (∀ q ∈ I.visible, q ∈ I'.visible → loc'.locate q = loc.locate q) ∧
        (∀ q ∈ I.visible, ∀ addr, P.baseOf s (loc.locate q) = some addr →
          bases'.owns I' q addr → P.baseOf r.state (loc'.locate q) = some addr) ∧
        r.output = (I.report I').map loc'.locate ∧
        r.time + potential r.state ≤ potential s + C*(1+L.length+r.output.length) ∧
        r.peak ≤ C*(1+I.left.length+I.right.length+L.length)

/-- Project physical side ownership to the public coordinate-level interface
for the calling convention that allocates a fresh base for each occurrence. -/
theorem BaseIdentity.coordinateSpec {P : Program}
    {rep : P.machine.State → Inputs → LocatorTable → Bases → Prop}
    {potential : P.machine.State → ℕ} {C : ℕ} (h : BaseIdentity P rep potential C) :
    Spec P.operations (fun s I loc => ∃ bases, rep s I loc bases) potential C := by
  constructor
  · rintro s I loc ⟨bases,hr⟩
    refine ⟨h.valid _ _ _ _ hr,?_⟩
    intro q hq
    obtain ⟨addr,⟨d,hd,rfl⟩,ha⟩ := h.deref _ _ _ _ hr _ hq
    change (P.baseOf s (loc.locate q)).bind (P.pointAt s) = some q
    simp [ha,h.stored _ _ _ _ hr d q hd]
  · rintro s I loc ⟨bases,hr⟩
    exact h.live _ _ _ _ hr
  · intro I hI
    exact (h.create I hI (fun _ => none) (by simp)).1
  · intro I hI r he
    obtain ⟨loc,bases,hr,_,_,hout,ht,hspace⟩ :=
      (h.create I hI (fun _ => none) (by simp)).2 r he
    exact ⟨loc,⟨bases,hr⟩,hout,ht,hspace⟩
  · rintro s I loc ⟨bases,hr⟩ d p L hL
    exact (h.replace _ _ _ _ hr d p L hL (fun _ => none) (by simp)).1
  · rintro s I loc ⟨bases,hr⟩ d p L hL r he
    obtain ⟨loc',bases',hr',_,hstable,_,hout,ht,hspace⟩ :=
      (h.replace _ _ _ _ hr d p L hL (fun _ => none) (by simp)).2 r he
    exact ⟨loc',⟨bases',hr'⟩,hout,hstable,ht,hspace⟩

/-- Side-aware pointer-machine target for Theorem 4 including shared input.
The coordinate-only interface follows by supplying fresh base records. -/
def ExistsMergerProgram : Prop :=
  ∃ (P : Program) (rep : P.machine.State → Inputs → LocatorTable → Bases → Prop)
    (potential : P.machine.State → ℕ) (C : ℕ), BaseIdentity P rep potential C

end DCH.Merger
