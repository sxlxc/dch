module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.TerminalValid
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open Dispatch Fusion GuardWindowBridge Schedule DisjointCoreBack.LocalSearch

/-- The part of a terminal dispatch supplied by the saved event bank.
A nil divider does not require any search certificate. -/
def TerminalStream (s : State) (z : SiteData) : Prop :=
  ∃ phy pool es xs query, saved s (Emit.source 3) = headE xs ∧ DisjointCoreBack.LocalSearch.Stream s.heap phy pool es xs ∧
    (xs.map Event.slot).Nodup ∧ (∀ i ∈ xs.map Event.slot, outsideSite z i) ∧
    Seed.Contains phy s.heap ∧ (∀ i ∈ phy, outsideSite z i) ∧
    ((Emit.ticket s query).row 2 ≠ .nil →
      (∃ base, Schedule.Valid base pool es (Emit.ticket s query)) ∧
      Nonempty (Clipped phy (Emit.ticket s query)))

variable {s u : State} {z : SiteData} {p q l r : Word}

theorem TerminalStream.move (events : TerminalStream s z) (hp : u.heap = s.heap)
    (bank : ∀ i, saved u (Emit.source i) = saved s (Emit.source i)) : TerminalStream u z := by
  obtain ⟨phy,pool,es,xs,query,pos,seq,nd,apart,sub,fixed,valid⟩ := events
  have eq : Emit.ticket u query = Emit.ticket s query := by simp [Emit.ticket,hp,bank]
  exact ⟨phy,pool,es,xs,query,(bank 3).trans pos,hp.symm ▸ seq,nd,apart,hp.symm ▸ sub,fixed,
    by rw [eq];exact valid⟩

theorem TerminalStream.empty (none : saved s (Emit.source 2) = .nil)
    (head : saved s (Emit.source 3) = .nil) : TerminalStream s z := by
  let a := z.lo.vertex
  let c : SymbolicBridgeSearch.SymSearchChain := ⟨1,fun _ => ⟨Option.none,a.point,Option.none⟩⟩
  let q : MergerBands.Update.Query := ⟨c,c,.point a.point a.cache,fun _ _ _ => Option.none,
    fun _ => a.node,fun _ => a.node,a.cache,⟨⟨0,0,1⟩,⟨0,0,1⟩⟩⟩
  refine ⟨∅,∅,[],[],q,head,trivial,by simp,by simp,?_,?_,fun h => (h none).elim⟩
  · intro i r h
    exact (Finmap.notMem_empty (Finmap.mem_of_lookup_eq_some h)).elim
  exact fun _ h => (Finmap.notMem_empty h).elim

def SeparateBounds (z : SiteData) := z.addr ≠ z.lo.addr ∧ z.addr ≠ z.hi.addr ∧ z.lo.addr ≠ z.hi.addr

theorem terminal_rows (rows : Worklist s.heap [z]) (ptr : s.reg (port 0) = .ptr z.addr)
    (tag : action z = .terminal) (root : z.handle = .nil) (items : z.inner = [])
    (sep : SeparateBounds z) (flags : saved s (arg 1) = {z with closed := true}.flags)
    (events : TerminalStream s z) :
    ∃ p q l r, SiteReady (Phase.ready s .nil) z p q l r .nil := by
  obtain ⟨⟨p,q,l,r,a,b,hd,lo,hi⟩,_⟩ := rows
  refine ⟨p,q,l,r,ptr,hd,⟨a,lo⟩,⟨b,hi⟩,?_⟩
  intro u pop
  have hp : u.heap = s.heap := by
    rw [pop.heap]
    apply Finmap.ext_lookup
    intro i
    by_cases e : i = z.addr
    · subst i
      exact (Finmap.lookup_insert _).trans hd.symm
    exact Finmap.lookup_insert_of_ne _ e
  have keep (i : Fin R_core) (x : i.val ≠ 0) (y : i.val ≠ 8) (d : i.val ≠ 9) :
      saved u i = saved s i := by
    rw [pop.bank]
    simp only [reg_saved,Phase.ready,Store.put,Function.update_of_ne (slots_ne (j:=anchor) x),
      Function.update_of_ne (slots_ne (j:=arg 8) y),Function.update_of_ne (slots_ne (j:=arg 9) d)]
  have out := events.move hp fun i => keep _ (by simp [Emit.source,cell])
    (by simp [Emit.source,cell];omega) (by simp [Emit.source,cell];omega)
  obtain ⟨_,_,_,_,_,pos,seq,nd,apart,sub,fixed,ok⟩ := out
  have pre := Phase.prepare_runs ptr hd
  rw [tag]
  refine .terminal ⟨(congrFun pop.bank _).trans pre.2.1,
    (keep _ (by decide) (by decide) (by decide)).trans flags,(congrFun pop.bank _).trans pre.2.2.2.1,
    ?_,pos,seq,nd,apart,sub,fixed,ok⟩ ((congrFun pop.bank _).trans pre.2.2.1)
    root (by simp [SiteData.entries,items]) items
  rw [hp]
  exact ⟨⟨p,q,l,r,.nil,hd⟩,⟨a,lo⟩,⟨b,hi⟩,sep.1,sep.2.1,sep.2.2⟩

theorem window_phaseOne_valid_terminal {d : WindowData} {J : Inputs} {G : Finset Point} {old : ℕ}
    (input : OpenedFrame s d J G old [z]) (tag : action z = .terminal)
    (root : z.handle = .nil) (items : z.inner = []) (sep : SeparateBounds z)
    (flags : saved s (arg 1) = {z with closed := true}.flags) (events : TerminalStream s z) :
    Phase.Valid s [z] (s.size+1) 0 0 := by
  obtain ⟨_,_,_,_,data⟩ := terminal_rows input.rows input.head tag root items sep flags events
  exact Phase.valid_terminal tag input.head input.zero data

end DCH.Unified.Merger.DisjointCoreTwoPhase
