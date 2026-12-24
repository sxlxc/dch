module

public import DCH.Parametric.TicketTreePool
public import DCH.Parametric.TicketTreeBind
public import DCH.Parametric.TicketTreePrice
import Mathlib.Tactic

/-! A second use of the ticket tree for deferred deletions. The owner word records
whether the archived point should be restored on its way out of the archive. -/
@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.TicketTree.Flags
open PointerMachine Columns.TreeMachine Merger.Physical.BridgeCode Kinetic
open Cslib.Algorithms.Lean RBTree
open scoped Classical

inductive Status where
  | absent | stale | revived
  deriving DecidableEq

variable {h frame k : ArenaRows} {s t : Wide} {b : TicketBook} {d e : Directory} {p q : Point}
  {n i j : ℕ} {f : Point → Status} {r : Record}

def encode (i : ℕ) : Status → Word
  | .absent => .nil
  | .stale => .ptr i
  | .revived => .scalar 1

def flags (pending restored : Finset Point) (p : Point) : Status :=
  if p∈restored then .revived else if p∈pending then .stale else .absent

structure Valid (h : ArenaRows) (s : Wide) (f : Point → Status) (n : ℕ)
    (d : Directory) (b : TicketBook) : Prop where
  tree : Local h (core s) d b
  one : Unique d b
  tickets : b.next≤n
  space : h.keys.card≤2*n
  known : ∀q,f q ≠ .absent → ∃i∈d.ids,d.coord i=q
  words : ∀i∈d.ids,d.owner i=encode i (f (d.coord i))

def State (h : ArenaRows) (s : Wide) (f : Point → Status) (n : ℕ) : Prop :=
  ∃d b,Valid h s f n d b

def Ready (h : ArenaRows) (s : Wide) (f : Point → Status) (n : ℕ) (p : Point) : Prop :=
  ∃d b,Valid h s f n d b ∧ ∃i∈d.ids,d.coord i=p ∧ s.reg 18=.ptr i

theorem Ready.state (a : Ready h s f n p) : State h s f n :=
  let ⟨d,b,v,_⟩ := a
  ⟨d,b,v⟩

theorem initial (root_ : s.reg 0=.nil) (count : s.reg 16=.nil)
    (power : s.reg 17=.nil) : State ∅ s (flags ∅ ∅) 0 := by
  refine ⟨_,_,Local.empty root_ count power,Unique.empty,le_rfl,?_,?_,?_⟩
  · simp
  · simp [flags]
  · simp [TicketTree.empty]

structure Keeps (s t : Wide) : Prop where
  root_ : t.reg 0=s.reg 0
  count : t.reg 16=s.reg 16
  exponent : t.reg 17=s.reg 17

theorem Valid.transfer (a : Valid h s f n d b) (save : Keeps s t) : Valid h t f n d b :=
  {a with tree := a.tree.transfer a.tree.model save.root_ save.count save.exponent}

theorem State.transfer (a : State h s f n) (save : Keeps s t) : State h t f n :=
  let ⟨d,b,v⟩ := a
  ⟨d,b,v.transfer save⟩

theorem Ready.transfer (a : Ready h s f n p) (save : Keeps s t) (ptr : t.reg 18=s.reg 18) :
    Ready h t f n p :=
  let ⟨d,b,v,i,m,eq,at_⟩ := a
  ⟨d,b,v.transfer save,i,m,eq,ptr.trans at_⟩

theorem record (a : Local h (core s) d b) (m : i∈d.ids) :
    ∃r : Record,h.lookup i=some r ∧ r 2=d.owner i := by
  have rd := a.model.rows i m
  rw [Arena.project_lookup] at rd
  obtain ⟨r,hit,w⟩ := Option.map_eq_some_iff.mp rd
  exact ⟨r,hit,congrFun w 2⟩

theorem Valid.replace (a : Valid h s f n d b) (mem : i∈d.ids) (key : d.coord i=p)
    (rd : h.lookup i=some r) (save : Keeps s t) (ptr : t.reg 18=.ptr i) (z : Status) :
    Ready (patch h i r (encode i z)) t (Function.update f p z) n p := by
  let w := encode i z
  refine ⟨d.bind i w,b,⟨(a.transfer save).tree.bound mem rd w (core t) rfl,⟨a.one.named,a.one.unique⟩,a.tickets,?_,?_,?_⟩,i,mem,key,ptr⟩
  · rw [patch_keys rd];exact a.space
  · intro q yes
    by_cases eq : q=p
    · exact ⟨i,mem,key.trans eq.symm⟩
    rw [Function.update_of_ne eq] at yes
    exact a.known _ yes
  · intro u mu
    change Function.update d.owner i w u=encode u (Function.update f p z (d.coord u))
    by_cases eq : u=i
    · subst u;rw [Function.update_self,key,Function.update_self]
    have diff : d.coord u≠p := fun same => eq (a.one.unique _ mu _ mem (same.trans key.symm))
    rw [Function.update_of_ne eq,Function.update_of_ne diff,a.words _ mu]

end DCH.Parametric.Outer.Catalog.TicketTree.Flags
