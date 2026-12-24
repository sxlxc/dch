module

public import DCH.Parametric.TicketStamp
import Mathlib.Tactic

/-! The pairs consumed by the physical stamping loop are exactly the
caller bases and input line tickets of the public merger packets. -/
@[expose] public section
noncomputable section
namespace DCH.Parametric.Ticket.Native
open PointerMachine RecordFields Merger Merger.Physical
open FingerTree.Code
open scoped Classical
local notation "P" => TwoSource.program

def stamps (id : Point→ℕ) (rows : List (Point×ℕ)) := rows.map (fun (p,i) => (i,id p))

private theorem prepared {rows : List (Point×ℕ)} (id : Point→ℕ) (e : Extra 1)
    (read : ℕ→Option Point) (points : ∀ p i,(p,i)∈rows → read i=some p) {p : Point} {i : ℕ}
    (located : read i=some p) (initial : e i 0=.ptr (id p) ∨ (p,i)∈rows) :
    (stamps id rows).foldl Stamp.put e i 0=.ptr (id p) := by
  apply Stamp.stamped e
  · intro t h
    obtain ⟨⟨q,a⟩,mem,pair⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
    exact congrArg id (Option.some.inj ((points q _ mem).symm.trans located))
  · exact initial.imp_right (fun h => List.mem_map.mpr ⟨(p,i),h,rfl⟩)

theorem create_delivery (I : Inputs) (legal : I.Legal) (reuse : Point→Option ℕ) (id : Point→ℕ) (fields : Extra 1) :
    let a := (P).marshal (P).blank I.left
    let b := (P).marshalUsing a.state reuse I.right
    let first := (P).start b.state (P).createLabel a.head b.head
    let marked := (stamps id (a.bases++b.bases)).foldl Stamp.put fields
    (∀q∈I.right,∀i,reuse q=some i → (q,i)∈a.bases) →
      ∃ res loc bs next,(P).evaluates first res ∧ Merger.Physical.Native.Rep res.state I loc bs ∧
        (Wide.program P 1).evaluates (state marked first) (Wide.result P next res) ∧
        Tagged next id I bs ∧ res.output=I.visible.map loc.locate := by
  dsimp only;intro policy
  obtain ⟨⟨r,ev⟩,post⟩ := TwoSource.create I legal reuse policy
  obtain ⟨loc,bs,rep,idL,idR,_,_,_,_⟩ := post r ev
  let a := (P).marshal (P).blank I.left
  let b := (P).marshalUsing a.state reuse I.right
  have pts : ∀q i,(q,i)∈a.bases++b.bases → (P).pointAt r.state i=some q := by
    intro q i h
    rcases List.mem_append.mp h with row|row
    · have seen : q∈I.left := ((P).marshal_points (P).blank I.left) ▸ List.mem_map_of_mem (f:=Prod.fst) row
      exact idL _ _ row ▸ TwoSource.stored rep (d:=false) seen
    · have seen : q∈I.right := ((P).marshalUsing_points a.state reuse I.right) ▸ List.mem_map_of_mem (f:=Prod.fst) row
      exact idR _ _ row ▸ TwoSource.stored rep (d:=true) seen
  exact create_tagged I legal reuse id _ policy (fun _ _ row => prepared id fields _ pts (pts _ _ row) (.inr row))

theorem replace_delivery (s : (P).machine.State) (I : Inputs) (loc : LocatorTable) (bs : Bases)
    (rep : Merger.Physical.Native.Rep s I loc bs) (d : Bool) (p : Point) (L : List Point) (legal : LegalReplace I d p L)
    (reuse : Point → Option ℕ) (policy : ∀q∈L,∀i,reuse q=some i → bs.owns I q i)
    (id : Point→ℕ) (fields : Extra 1) (old : Tagged fields id I bs) :
    let pack := (P).marshalUsing s reuse L
    let first := (P).start pack.state (if d then TwoSource.right else TwoSource.left) (.ptr (loc.locate p)) pack.head
    let marked := (stamps id pack.bases).foldl Stamp.put fields
    ∃ res loc' bs' next,(P).evaluates first res ∧ Merger.Physical.Native.Rep res.state (I.replace d p L) loc' bs' ∧
      (Wide.program P 1).evaluates (state marked first) (Wide.result P next res) ∧
      Tagged next id (I.replace d p L) bs' ∧ res.output=(I.report (I.replace d p L)).map loc'.locate := by
  dsimp only
  let pack := (P).marshalUsing s reuse L
  let first := (P).start pack.state (if d then TwoSource.right else TwoSource.left) (.ptr (loc.locate p)) pack.head
  obtain ⟨dir,l,r,A,B,es,xs,data,_,_⟩ := Merger.Physical.Native.input (ca:=TwoSource.start)
    (la:=TwoSource.left) (ra:=TwoSource.right) rep d p L reuse policy
  have pts : ∀q i,(q,i)∈pack.bases → (P).pointAt first i=some q := by
    intro q i h
    have bp : xs.map (fun c : Cell => (c.point,c.base))=pack.bases := data.bases
    rw [←bp] at h
    obtain ⟨x,mem,eq⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨row,lk,vx,vy⟩ := (SourceSplice.Chain.hasPayload data.chain mem).2
    change first.heap.lookup x.base=some row at lk
    simp only [Program.pointAt,show (P).field 0=(0 : Fin 9) from rfl,show (P).field 1=(1 : Fin 9) from rfl,lk]
    change (match row 0 with | .scalar a => (match row 1 with | .scalar b => some (a,b) | _ => none) | _ => none)=some x.point
    rw [vx,vy]
  apply replace_tagged s I loc bs rep d p L legal reuse policy id
  · intro side q member
    have stored := TwoSource.stored rep member
    have present : (P).pointAt first (bs side q)=some q := by
      cases h : s.heap.lookup (bs side q) with
      | none => simp [Program.pointAt,h] at stored
      | some row =>
        have extended : first.heap.lookup (bs side q)=some row := data.ext _ _ h
        simpa [Program.pointAt,h,extended] using stored
    exact prepared id fields _ pts present (.inl (old _ _ member))
  · exact fun q i row => prepared id fields _ pts (pts q i row) (.inr row)

theorem stamps_wire (id : Point→ℕ) (ps : List (Point×ℕ)) :
    stamps id ps=wire ps (named id (ps.map Prod.fst)) := (wire_named id ps).symm

private theorem packet_nodes {h : Merger.Heap P} {xs : List Cell} (cells : Chain h 1 xs) :
    Nodes P h (head xs) (xs.map Cell.addr) (xs.map Cell.base) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨r,look,base,link,_,rest⟩ := cells
    exact .cons look base (link ▸ ih rest)

/-- The merger packet itself supplies the base-address stream. Additional
caller records may contain the separate linked input-ticket stream. -/
theorem stamp_packet {s m : Memory} {I dir l r A B es d p L xs pkt}
    (input : Merger.Physical.Native.Input s m xs pkt I dir l r A B es d p L)
    (id : Point→ℕ) (e : Extra 1) (ambient : Merger.Heap P) (frame : Extends m.heap ambient)
    (regs : Fin 7→Word) (packetHead : regs 0=m.regs 1)
    {ids} (tickets : Nodes P ambient (regs 1) ids (L.map id)) :
    let start : Store 7 ((P).machine.fields+1) := ⟨regs,heap e ambient⟩
    ∃t,(Stamp.program P).Runs start t (15*L.length+9) start.size ∧
      t.heap=heap ((stamps id pkt).foldl Stamp.put e) ambient ∧ t.reg 0=.nil ∧ t.reg 1=.nil := by
  have rows := frame.chain input.chain
  have baseStream := packet_nodes rows
  have data : (stamps id pkt).map Prod.fst=xs.map Cell.base := by simp [stamps,←input.bases,List.map_map,Function.comp_def]
  have tags : (stamps id pkt).map Prod.snd=L.map id := by simp [stamps,←input.bases,←input.source,List.map_map,Function.comp_def]
  have len : (stamps id pkt).length=L.length := by simp [stamps,←input.bases,←input.source]
  have bound : ∀ v∈stamps id pkt,v.1∈ambient.keys := by
    intro v hv
    rw [←input.bases] at hv
    obtain ⟨⟨q,a⟩,mem,rfl⟩ := List.mem_map.mp hv
    obtain ⟨x,row,eq⟩ := List.mem_map.mp mem
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨_,lk,_,_⟩ := (SourceSplice.Chain.hasPayload rows row).2
    exact Finmap.mem_of_lookup_eq_some lk
  rw [←len]
  exact Stamp.stamp P e regs (data ▸ (packetHead.trans input.head) ▸ baseStream) (tags ▸ tickets) bound

end DCH.Parametric.Ticket.Native
