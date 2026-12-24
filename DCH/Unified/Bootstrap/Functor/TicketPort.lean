module

public import DCH.Unified.Bootstrap.Functor.ClearBank
public import DCH.Unified.Bootstrap.Functor.RebasePrimary
import Mathlib.Tactic

/-! Ticket operations share the four dictionary registers with the
cabinet. Their scratch registers never overlap the saved primary or
navigation parameters. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog Primal.Physical
open PrimaryCatalog PrimaryTicket PolyNav Cabinet FunctorQuery
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} {J : PhysJoinDelete M} {S : PhysSecondary hp X}
  {j cp amount : ℕ} {u : Phase M hp j} {x : Image S j}


open Merger.Physical.BridgeCode (Script Atom ops)

def copyPoint (J : PhysJoinDelete M) (S : PhysSecondary hp X) : Script (Regs J S) 12 :=
  ops [.assignment (.copy (low J S (rX 2)) (ticketMap J S 6)),
    .assignment (.copy (low J S (rY 2)) (ticketMap J S 13))]

def withPoint (P : Routine TicketRegs 12) (J : PhysJoinDelete M) (S : PhysSecondary hp X) :=
  Routine.seq (guard J S) ((copyPoint J S).code (guard J S))
    (RegisterMap.program P (ticketMap J S))

def Apart (s t : Mem J S) := ∀ i, i ∉ Set.range (ticketMap J S) → t.reg i = s.reg i

theorem Apart.bank {s t : Mem J S} (h : Apart s t) (i : Fin 16) (hi : 4 ≤ i.val) :
    t.reg (saved J S i) = s.reg (saved J S i) := by
  apply h
  rintro ⟨k, eq⟩
  have e := congrArg Fin.val eq
  simp only [ticketMap, route, Function.Embedding.coeFn_mk] at e
  split_ifs at e <;> simp [saved, low, rBank, Cabinet.R] at e <;> omega

theorem Apart.low_eq {s t : Mem J S} (h : Apart s t) (i : Fin (Cabinet.R 2)) (hi : i.val < 6) :
    t.reg (low J S i) = s.reg (low J S i) := by
  apply h
  rintro ⟨k, eq⟩
  have e := congrArg Fin.val eq
  simp only [ticketMap, route, Function.Embedding.coeFn_mk] at e
  split_ifs at e <;> simp [saved, low, rBank, Cabinet.R] at e <;> omega

def BookAt (s : Mem J S) (tickets : Rows 12) (b : TicketBook) (dir : TicketState) :=
  TicketRep12 tickets b (s.reg (saved J S 0)) (s.reg (saved J S 1))
    (s.reg (saved J S 2)) (s.reg (saved J S 3)) dir

theorem bookAt_input (ok : Valid J cp u x amount) {s : Mem J S}
    (args : ∀ k, s.reg (saved J S k) = x.bank k) : BookAt s x.tickets u.book x.dir := by
  unfold BookAt
  rw [args, args, args, args]
  exact ok.book

theorem copyPoint_runs (s : Mem J S) {p : Point} {ts b dir}
    (book : BookAt s ts b dir)
    (x : s.reg (low J S (rX 2)) = .scalar p.1)
    (y : s.reg (low J S (rY 2)) = .scalar p.2) :
    ∃ v, ((copyPoint J S).code (guard J S)).Runs s v 4 s.size ∧ v.heap = s.heap ∧ Apart s v ∧
      BookAt v ts b dir ∧ v.reg (ticketMap J S 6) = .scalar p.1 ∧
      v.reg (ticketMap J S 13) = .scalar p.2 := by
  let v := (s.put (ticketMap J S 6) (.scalar p.1)).put (ticketMap J S 13) (.scalar p.2)
  have y6 : low J S (rY 2) ≠ ticketMap J S 6 := by
    intro e
    have := congrArg Fin.val e
    simp [ticketMap, route, low, rY, Cabinet.R, TicketRegs] at this
  have ev : (copyPoint J S).exec s = some v := by
    simp only [copyPoint, ops, Script.exec, Atom.exec, Assignment.eval, Store.put, v, x, Function.update_of_ne y6, y, Option.bind_some]
  have keep (i) (ne : i ≠ ticketMap J S 6) (ne' : i ≠ ticketMap J S 13) :
      v.reg i = s.reg i := by simp [v, Store.put, ne, ne']
  refine ⟨v, ((copyPoint J S).sound _ ev).1, rfl,
    fun i hi => keep i (fun e => hi ⟨_, e.symm⟩) (fun e => hi ⟨_, e.symm⟩), ?_, ?_, rfl⟩
  · have same (i : Fin TicketRegs) (a : i ≠ 6) (b : i ≠ 13) :=
      keep (ticketMap J S i) (fun e => a ((ticketMap J S).injective e)) (fun e => b ((ticketMap J S).injective e))
    change TicketRep12 ts _ (v.reg (ticketMap J S 0)) (v.reg (ticketMap J S 16))
      (v.reg (ticketMap J S 17)) (v.reg (ticketMap J S 23)) _
    rw [same 0 (by decide) (by decide), same 16 (by decide) (by decide),
      same 17 (by decide) (by decide), same 23 (by decide) (by decide)]
    exact book
  · simp [v, Store.put]

theorem finishTicket {P : Routine TicketRegs 12} {s v : Mem J S} {work peak : ℕ}
    {z : PointerMachine.Store TicketRegs 12} {ts b d}
    (copy : ((copyPoint J S).code (guard J S)).Runs s v 4 s.size) (keep : Apart s v)
    (run : P.Runs (RegisterMap.gather (ticketMap J S) v) z work peak)
    (book : TicketRep12 ts b (z.reg 0) (z.reg 16) (z.reg 17) (z.reg 23) d) :
    ∃ t, (withPoint P J S).Runs s t (5 + work) (max s.size peak) ∧ t.heap = z.heap ∧
      Apart s t ∧ BookAt t ts b d ∧ ∀ i, t.reg (ticketMap J S i) = z.reg i := by
  obtain ⟨t, go, ht, inside, outside⟩ := PolyNavAlloc.regMap_emb_runs _ (ticketMap J S) v run
  refine ⟨t, Routine.seq_runs (guard J S) copy go, ht,
    fun i hi => (outside i hi).trans (keep i hi), ?_, inside⟩
  change TicketRep12 ts _ (t.reg (ticketMap J S 0)) (t.reg (ticketMap J S 16))
    (t.reg (ticketMap J S 17)) (t.reg (ticketMap J S 23)) _
  rwa [inside, inside, inside, inside]

end DCH.Unified.Bootstrap.Functor
