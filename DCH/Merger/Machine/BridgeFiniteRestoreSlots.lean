module

public import DCH.Merger.Machine.BridgeFiniteRestoreFrame

/-! Run the two physical survivor slots consecutively. Each slot executes
only when its pointer survived retirement. The second call is framed
against the first ticket's actual address. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RepairBatch.SupportSeek
open PointerMachine FingerTree.Code SourceSplice Capture RayScan Overlay CertificateDifference
open FiniteQueue (Ticket)
open scoped Classical

def bothSlots (d : Bool) : Routine R F := .seq 5 (checkOne d false 66) (checkOne d true 67)
def slotsCost (d : Bool) (n : ℕ) := (oneCost d false 66 n+1)+1+(oneCost d true 67 n+1)

theorem member_id {a : Option Ticket} {o : Option Tagged} {addr : Tagged→ℕ}
    (id : a.map Ticket.id=o.map addr) (tag : a.map Ticket.tagged=o) {q : Ticket} (mem : q∈a) :
    q.tagged∈o ∧ q.id=addr q.tagged := by
  cases a with
  | none => cases mem
  | some k =>
    obtain rfl : k=q := Option.mem_some_iff.mp mem
    subst o
    exact ⟨rfl,Option.some.inj id⟩

structure SlotsReady (W : Context) (I J : Inputs) (p : Point) (d : Bool) (n : ℕ) (addr : Tagged→ℕ)
    (o : Bool→Option Tagged) (s : Mem) : Prop where
  listed : ∀g z,z∈o g ↔ z∈remaining I J p g
  physical : ∀g z,z∈o g → ∃P : Packet W I d g z addr n,P.At s
  heads : ∀g,s.reg (if g then 67 else 66)=name ((o g).map addr)
  points : ∀i,(W.xs i).map Cell.point=UpperChain (J.side i).toFinset
  sources : ∀i,Thread s.heap (W.roots i) (W.xs i)
  header : s.reg (BridgeCode.header d)=.ptr (W.roots d)
  nul : s.reg 5=.nil
  zero : s.reg 19=.scalar 0

structure Held (W : Context) (J : Inputs) (o : Bool→Option Tagged) (addr : Tagged→ℕ)
    (a b : Option Ticket) (s : Mem) : Prop where
  ids : ∀g,(if g then b else a).map Ticket.id=(o g).map addr
  tags : ∀g,(if g then b else a).map Ticket.tagged=o g
  ports : s.reg 66=queueHead a ∧ s.reg 67=queueHead b
  valid : ∀q∈b.toList++a.toList,TicketAt W J q s.heap

theorem two {W I J p d n addr o s} (ready : SlotsReady W I J p d n addr o s)
    (oldOK : I.Legal) (oldGP : GeneralPosition I.points) (oldEx : exclusive I)
    (ok : J.Legal) (gp : GeneralPosition J.points) (ex : exclusive J)
    (unique : Set.InjOn addr I.eventSet) (private_ : ∀z∈o false,W.loc p≠addr z) :
    ∃(t : Mem) (a b : Option Ticket),(bothSlots d).Runs s t (slotsCost d n) s.size ∧ Held W J o addr a b t ∧
      Frame s t ((o false).toList.map addr++(o true).toList.map addr) := by
  have mem (g z) (m : z∈o g) := Finset.mem_inter.mp ((ready.listed g z).mp m)
  have tag (g z) (m : z∈o g) := (Finset.mem_filter.mp (mem g z m).1).2.1
  have old (g z) (m : z∈o g) := (Finset.mem_filter.mp (mem g z m).1).1
  have apart : ∀z∈o false,∀w∈o true,addr z≠addr w := by
    intro z mz w mw same
    have eq := unique (old _ _ mz) (old _ _ mw) same
    exact Finset.disjoint_left.mp (remaining_disjoint I J p) ((ready.listed false z).mp mz) (eq ▸ (ready.listed true w).mp mw)
  obtain ⟨u,a,first,ia,ta,va,frameA⟩ := optional (o false) 66 s (.inl rfl) ok gp ex
    (fun z mz => ⟨(mem _ _ mz).2,tag _ _ mz,ready.physical false z mz⟩) (ready.heads false) ready.points ready.sources ready.header ready.nul ready.zero
  have away {z} (mz : z∈o true) : addr z∉(o false).toList.map addr := by
    intro hit;obtain ⟨v,in_,eq⟩ := List.mem_map.mp hit
    exact apart v (Option.mem_toList.mp in_) z mz eq
  have protect (u : Point) (g) : W.room u g∉(o false).toList.map addr := by
    intro hit;obtain ⟨v,in_,eq⟩ := List.mem_map.mp hit
    obtain ⟨P,res⟩ := ready.physical false v (Option.mem_toList.mp in_)
    exact res.private_ u g eq.symm
  have keepPort {z} (mz : z∈o true) :
      (if true then (eventEntry W I addr z).left else (eventEntry W I addr z).right)∉(o false).toList.map addr := by
    have atPivot := (EndpointIndex.incident_iff oldOK oldGP oldEx (old _ _ mz) (tag _ _ mz)).mp (mem _ _ mz).1
    change (RequestQueue.partner I z).1=p at atPivot
    change W.loc (RequestQueue.partner I z).1∉_
    rw [atPivot]
    rintro hit;obtain ⟨v,m,eq⟩ := List.mem_map.mp hit
    exact private_ _ (Option.mem_toList.mp m) eq.symm
  obtain ⟨t,b,second,ib,tb,vb,frameB⟩ := optional (o true) 67 u (.inr rfl) ok gp ex (by
    intro z mz
    obtain ⟨P,stored⟩ := ready.physical true z mz
    exact ⟨(mem _ _ mz).2,tag _ _ mz,P,frameA.packet stored (away mz) protect (keepPort mz)⟩)
    ((frameA.regs 67 (by decide)).trans (ready.heads true)) ready.points (fun i => frameA.thread (ready.sources i))
    ((frameA.regs _ (by cases d <;> decide)).trans ready.header) ((frameA.regs 5 (by decide)).trans ready.nul)
    ((frameA.regs 19 (by decide)).trans ready.zero)
  have f := frameA.trans frameB
  have ptr (slot : Reg) (v : Option Ticket) (g) (id : v.map Ticket.id=(o g).map addr)
      (base : s.reg slot=name ((o g).map addr)) (safe : slot∉scratch) : t.reg slot=queueHead v := by
    rw [f.regs slot safe,base,←id]
    cases v <;> rfl
  refine ⟨t,a,b,(Routine.seq_runs 5 first second).mono le_rfl (by simp [Store.size,frameA.keys]),⟨?_,?_,
    ⟨ptr 66 a false ia (ready.heads false) (by decide),ptr 67 b true ib (ready.heads true) (by decide)⟩,?_⟩,f⟩
  · intro g;cases g;exact ia;exact ib
  · intro g;cases g;exact ta;exact tb
  · intro q m;rcases List.mem_append.mp m with hi|lo
    · exact vb q (Option.mem_toList.mp hi)
    · have h := member_id ia ta (Option.mem_toList.mp lo)
      apply frameB.ticket (va q (Option.mem_toList.mp lo))
      rintro hit;obtain ⟨v,m,eq⟩ := List.mem_map.mp hit
      exact apart q.tagged h.1 v (Option.mem_toList.mp m) (h.2.symm.trans eq.symm)

end DCH.Merger.Physical.BridgeCode.RepairBatch.SupportSeek
