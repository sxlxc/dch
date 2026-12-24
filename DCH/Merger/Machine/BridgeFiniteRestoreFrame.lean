module

public import DCH.Merger.Machine.BridgeFiniteSurvivorPorts

/-! Exact interference of the two surviving-slot repairs. The four writes
are confined to their own IDs. Source links, payloads, homogeneous columns,
the birth list, and the retire list are untouched. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RepairBatch.SupportSeek
open PointerMachine FingerTree.Code SourceSplice Capture RayScan Overlay CertificateDifference
open scoped Classical

def scratch : List Reg := [22,23,30,31,32,36,37,68,69,70,71,72,73,74]
def supportFields : List (Fin 9) := [2,3,5,6]

structure Frame (s t : Mem) (ids : List ℕ) : Prop where
  keys : t.heap.keys=s.heap.keys
  field : ∀j f,j∉ids ∨ f∉supportFields → read t.heap j f=read s.heap j f
  regs : ∀k : Reg,k∉scratch → t.reg k=s.reg k

theorem Frame.refl (s : Mem) : Frame s s [] := ⟨rfl,fun _ _ _ => rfl,fun _ _ => rfl⟩

theorem Frame.trans {s t u ids ids'} (a : Frame s t ids) (b : Frame t u ids') : Frame s u (ids++ids') := by
  refine ⟨b.keys.trans a.keys,?_,fun k m => (b.regs k m).trans (a.regs k m)⟩
  intro j f m
  exact (b.field j f (m.imp_left (fun off j_ => off (List.mem_append_right _ j_)))).trans
    (a.field j f (m.imp_left (fun off j_ => off (List.mem_append_left _ j_))))

theorem Frame.of_record {s t : Mem} {q : FiniteQueue.Ticket} (heap : t.heap=recorded s.heap q.proposal)
    (col : Column s.heap (q.id,q.x)) (regs : ∀k : Reg,k∉scratch → t.reg k=s.reg k) : Frame s t [q.id] := by
  have live : q.id∈s.heap.keys := Finmap.mem_of_lookup_eq_some (fetch col.choose_spec.2.1).choose_spec.1
  refine ⟨(congrArg Finmap.keys heap).trans (recorded_keys ..),?_,regs⟩
  intro j f safe
  rw [heap,recorded_read (p:=q.proposal) live]
  simp only [List.mem_singleton] at safe
  rcases safe with out|safe
  · change j≠q.proposal.row at out;simp [out]
  · simp only [supportFields,List.mem_cons,List.not_mem_nil,or_false,not_or] at safe
    simp [safe]

theorem Frame.thread {s t ids r xs} (v : Frame s t ids) (thread : Thread s.heap r xs) : Thread t.heap r xs :=
  VisibleFlags.Thread.copy thread fun j f allowed => v.field j f (.inr (by rcases allowed with rfl|rfl|rfl <;> decide))

theorem Frame.ticket {s t ids W J q} (v : Frame s t ids) (prev : TicketAt W J q s.heap) (away : q.id∉ids) :
    TicketAt W J q t.heap := by
  apply prev.keep v.keys
  intro j f read_
  rcases read_ with ⟨rfl,_⟩|⟨i,⟨_,rfl⟩|⟨_,rfl|rfl⟩⟩
  · exact v.field _ _ (.inl away)
  all_goals exact v.field _ _ (.inr (by decide))

theorem Frame.packet {s t ids W I d g z addr n} {P : Packet W I d g z addr n} (v : Frame s t ids) (old : P.At s)
    (event : addr z∉ids) (rooms : ∀u f,W.room u f∉ids)
    (locator : (if g then (eventEntry W I addr z).left else (eventEntry W I addr z).right)∉ids) : P.At t := by
  let e := eventEntry W I addr z
  have eq (j) (f : Fin 9) (out : j∉ids ∨ f∉supportFields) {w} (rd : read s.heap j f=some w) : read t.heap j f=some w :=
    (v.field _ _ out).trans rd
  obtain ⟨⟨a,b⟩,l,out,r,inc,liveL,liveR⟩ := old.idx
  refine ⟨⟨⟨eq _ _ (.inl event) a,eq _ _ (.inl event) b⟩,eq _ _ (.inr (by decide)) l,eq _ _ (.inl (rooms _ _)) out,
      eq _ _ (.inr (by decide)) r,eq _ _ (.inl (rooms _ _)) inc,v.keys ▸ liveL,v.keys ▸ liveR⟩,
    eq _ _ (.inr (by decide)) old.first,eq _ _ (.inr (by decide)) old.last,eq _ _ (.inl locator) old.pivot,
    eq _ _ (.inr (by cases g <;> decide)) old.guard_,?_,old.private_⟩
  obtain ⟨den,pos,num,scale⟩ := old.column
  exact ⟨den,pos,eq _ _ (.inr (by decide)) num,eq _ _ (.inr (by decide)) scale⟩

def checkOne (d g : Bool) (slot : Reg) := Routine.branch (.equal slot 5) (.skip R F) (prepareOne d g slot)

theorem optional {W I J d g addr n} (opt : Option Tagged) (slot : Reg) (s : Mem) (kSlot : slot=66 ∨ slot=67)
    (ok : J.Legal) (gp : GeneralPosition J.points) (ex : exclusive J)
    (available : ∀z∈opt,z∈J.eventSet ∧ z.tag=.finite ∧ ∃P : Packet W I d g z addr n,P.At s)
    (port : s.reg slot=name (opt.map addr)) (points : ∀i,(W.xs i).map Cell.point=UpperChain (J.side i).toFinset)
    (sources : ∀i,Thread s.heap (W.roots i) (W.xs i)) (header_ : s.reg (header d)=.ptr (W.roots d))
    (nul : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    ∃(t : Mem) (q : Option FiniteQueue.Ticket),(checkOne d g slot).Runs s t (oneCost d g slot n+1) s.size ∧
      q.map FiniteQueue.Ticket.id=opt.map addr ∧ q.map FiniteQueue.Ticket.tagged=opt ∧
      (∀a∈q,TicketAt W J a t.heap) ∧ Frame s t (opt.toList.map addr) := by
  cases opt with
  | none =>
    have test : (Comparison.equal slot 5).target s=some true := by simp [Comparison.target,port,nul,name]
    exact ⟨s,none,(Routine.branch_runs (P:=Routine.skip R F) (Q:=prepareOne d g slot) test (Routine.skip_runs s)).mono (by unfold oneCost rebuildCost;omega) (by simp),
      rfl,rfl,by simp,Frame.refl s⟩
  | some z =>
    obtain ⟨seen,finite,P,at_⟩ := available z rfl
    have test : (Comparison.equal slot 5).target s=some false := by simp [Comparison.target,port,nul,name]
    obtain ⟨t,q,go,id,tag,valid,heap,regs⟩ := one P slot s kSlot ok gp ex seen finite at_ port points sources header_ nul zero
    have x : q.x=z.point.1 := congrArg (fun z : Tagged => z.point.1) tag
    have base : Column s.heap (q.id,q.x) := by rw [id,x];exact at_.column
    have fin := Frame.of_record heap base regs
    exact ⟨t,some q,(Routine.branch_runs (P:=Routine.skip R F) (Q:=prepareOne d g slot) test go).mono (by omega) (by simp),
      congrArg some id,congrArg some tag,fun a m => (Option.mem_some_iff.mp m) ▸ valid,by simpa only [Option.toList_some,List.map_singleton,id] using fin⟩

end DCH.Merger.Physical.BridgeCode.RepairBatch.SupportSeek
