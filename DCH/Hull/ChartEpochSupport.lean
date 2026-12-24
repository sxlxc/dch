module

public import DCH.Hull.ChartEpochWired
import Mathlib.Tactic

/-! Protect a primary or query subheap through ticket issue, owner
lookup and roster editing. A footprint identifies the exact register
and row values used by that component. The same footprint is readable
at primary entry, even though other rows changed or were added. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric IntervalTree Outer.Catalog
open Sentinels.Symbolic.RecordKeys.VerticalPathMachine (Kept)
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}
  {a b : State hs hp j}

structure Footprint (K : ℕ) where
  use : Finset (Fin K)
  part : Store K 6

structure Footprint.Readable (F : Footprint K) (m : Store K 6) : Prop where
  regs : ∀i∈F.use,m.reg i=F.part.reg i
  rows : ∀i row,F.part.heap.lookup i=some row → m.heap.lookup i=some row

structure Safe (P : Controller hs hp K) (a : State hs hp j) (m : Store K 6) (F : Footprint K) :
    Prop where
  registers : ∀i∈F.use,P.wiring.Outside i ∧ i≠P.wiring.header.live ∧
    i≠P.wiring.header.points ∧ i≠P.wiring.header.arena
  rows : ∀v addr d,P.wiring.Entry a v addr d a.book m →
    ∀i∈F.part.heap.keys,i∉d.area ∧ i∉v.live

theorem transfer {s u : Memory K 6} {h k : Rows 6} {F : Footprint K}
    (regs : P.wiring.Preserved s u) (cells : P.Unchanged a ⟨s.extra,h⟩ k)
    (safe : P.Safe a ⟨s.extra,h⟩ F) (old : F.Readable ⟨s.extra,h⟩) :
    F.Readable ⟨u.extra,k⟩ := by
  obtain ⟨v,addr,d,entry,keep⟩ := cells
  constructor
  · intro i used
    obtain ⟨free,no,points,chain⟩ := safe.registers i used
    exact (regs i free no points chain).trans (old.regs i used)
  · intro i row read
    have rd := old.rows i row read
    obtain ⟨outside,absent⟩ := safe.rows v addr d entry i (Finmap.mem_of_lookup_eq_some read)
    exact (keep i (Finmap.mem_of_lookup_eq_some rd) outside absent).trans rd

variable {op : Routine (9+K) 6} {p : Point} {cr : ℕ} {t : Memory K 6} {h frame : Rows 6}

/-- The same memory bound used for the primary continuation already
holds on its input, including the caller's frame. -/
theorem Delivered.size (delivered : P.Delivered X mono op a b p cr t h frame)
    (bound : ∀ m,P.Current X mono a cr m → m.size≤P.room j) :
    t.size≤P.compiler.room j+frame.keys.card := by
  obtain ⟨s,own,u,eq,_,old,_,run,_,read,_⟩ := delivered.history
  exact read.output_size.trans (run.output_size.trans
    (handoff_peak (cells:=P.cells) (j:=j) eq (bound _ old)))

/-- Use a support witness from the original private state directly.
The consumer can instantiate the predicate with its own subheap
representation without an additional physical persistence axiom. -/
theorem Delivered.transfer (delivered : P.Delivered X mono op a b p cr t h frame)
    (uses : Footprint K → Prop)
    (saved : ∀ m,P.Current X mono a cr m →
      ∃F : Footprint K,P.Safe a m F ∧ F.Readable m ∧ uses F) :
    ∃F : Footprint K,F.Readable ⟨t.extra,h⟩ ∧ uses F := by
  obtain ⟨s,own,u,_,_,old,_,_,regs,_,_,eq,kept⟩ := delivered.history
  obtain ⟨F,safe,read,data⟩ := saved _ old
  rw [eq]
  exact ⟨F,Controller.transfer regs kept safe read,data⟩

theorem Footprint.Readable.project {F : Footprint K} {m : Store K 6}
    (read : F.Readable m) : Kept (Arena.project F.part.heap) (Arena.project m.heap) := by
  intro i row rd
  rw [Arena.project_lookup] at rd ⊢
  obtain ⟨r,lookup,eq⟩ := Option.map_eq_some_iff.mp rd
  rw [read.rows _ _ lookup,Option.map_some,eq]

theorem closed_of_kept {h k : Rows 4} {root : Word}
    (valid : Closed h root) (reads : Kept h k) : Closed k root := by
  obtain ⟨area,in_,top,rows⟩ := valid
  refine ⟨area,?_,top,?_⟩
  · intro i hi
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp (in_ hi)
    exact Finmap.mem_of_lookup_eq_some (reads _ _ rd)
  · intro i hi row rd
    obtain ⟨r,lookup⟩ := Finmap.mem_iff.mp (in_ hi)
    cases Option.some.inj (rd.symm.trans (reads _ _ lookup))
    exact rows _ hi _ lookup

structure Query (P : Controller hs hp K) (X : Index hp) (a : State hs hp j) (F : Footprint K) :
    Prop where
  root : P.root∈F.use
  closed : Closed (Arena.project F.part.heap) (F.part.reg P.root)
  index : layer hs X a (Arena.project F.part.heap) (F.part.reg P.root)

theorem Delivered.query (delivered : P.Delivered X mono op a b p cr t h frame)
    (saved : ∀ m,P.Current X mono a cr m →
      ∃F : Footprint K,P.Safe a m F ∧ F.Readable m ∧ P.Query X a F) :
    Closed (Arena.project h) (t.extra P.root) ∧
      layer hs X a (Arena.project h) (t.extra P.root) := by
  obtain ⟨F,read,query⟩ := delivered.transfer _ saved
  have eq : t.extra P.root=F.part.reg P.root := read.regs P.root query.root
  rw [eq]
  exact ⟨closed_of_kept query.closed read.project,Layer.mono query.index read.project⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
