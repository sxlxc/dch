module

public import DCH.Merger.Machine.NativeABI
public import DCH.Merger.Machine.RetainedHistory
import Mathlib.Tactic

/-! Decode any legal replacement on the common public ABI, including
arbitrary permitted reuse of a caller base. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.Native
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

variable {N : ℕ} {a : Link.Bytecode N} {ca la ra : Fin N}
local notation "P" => Branch.native a ca la ra

structure Input (s m : Memory) (xs : List Cell) (pkt : List (Point × ℕ)) (I : Inputs) (dir l r : ℕ) (A B : List Cell)
    (es : List Item) (d : Bool) (p : Point) (L : List Point) : Prop where
  ready : Ready s I dir l r A B es
  cover : Covered s.heap dir l r A B es
  source : xs.map Cell.point=L
  bases : xs.map (fun z => (z.point,z.base))=pkt
  chain : Chain m.heap 1 xs
  ext : Extends s.heap m.heap
  fresh : ∀ i∈xs.map Cell.addr,i∉s.heap.keys
  size : m.heap.keys.card≤s.heap.keys.card+2*L.length
  packet : ∀ i∈m.heap.keys, i∈s.heap.keys ∨ i∈xs.map Cell.addr ∨ i∈xs.map Cell.base
  arg : m.regs 0=.ptr (locate es p)
  head : m.regs 1=Physical.head xs
  root : m.regs 9=.ptr dir

/-- Source representation and marshalled occurrences on a shared heap. Private
certificate and temporary rows may coexist with the merger's source records. -/
structure OpenInput (s m : Memory) (xs : List Cell) (pkt : List (Point × ℕ)) (I : Inputs) (dir l r : ℕ) (A B : List Cell)
    (es : List Item) (d : Bool) (p : Point) (L : List Point) : Prop where
  ready : Ready s I dir l r A B es
  source : xs.map Cell.point=L
  bases : xs.map (fun z => (z.point,z.base))=pkt
  chain : Chain m.heap 1 xs
  ext : Extends s.heap m.heap
  fresh : ∀ i∈xs.map Cell.addr,i∉s.heap.keys
  arg : m.regs 0=.ptr (locate es p)
  head : m.regs 1=Physical.head xs
  root : m.regs 9=.ptr dir

theorem Input.openInput {s m xs pkt I dir l r A B es d p L} (v : Input s m xs pkt I dir l r A B es d p L) :
    OpenInput s m xs pkt I dir l r A B es d p L :=
  ⟨v.ready,v.source,v.bases,v.chain,v.ext,v.fresh,v.arg,v.head,v.root⟩

instance {s m xs pkt I dir l r A B es d p L} : Coe (Input s m xs pkt I dir l r A B es d p L)
    (OpenInput s m xs pkt I dir l r A B es d p L) := ⟨Input.openInput⟩

theorem input_blank {s : (withCode a).State} {I loc bs} (state : Rep s I loc bs) (d : Bool) (p : Point)
    (L : List Point) (reuse : Point → Option ℕ) (policy : ∀ q∈L,∀ i,reuse q=some i → bs.owns I q i) :
    let pack := (P).marshalUsing s reuse L
    let start := (P).start pack.state (if d then ra else la) (.ptr (loc.locate p)) pack.head
    ∃ dir l r A B es xs, Input (memory s) (memory start) xs pack.bases I dir l r A B es d p L ∧
      bs=basesOf A B ∧ loc.locate=locate es ∧ (∀q∈xs,FingerTree.Code.read (memory start).heap q.addr 5=some .nil) := by
  obtain ⟨dir,l,r,A,B,es,ready,cover,rfl,rfl⟩ := state
  let pack := (P).marshalUsing s reuse L
  let start := (P).start pack.state (if d then ra else la) (.ptr (locate es p)) pack.head
  obtain ⟨xs,dec⟩ := decode_packet (code:=a) (entry:=ca) s reuse L (by
    intro q hq i eq
    obtain ⟨t,member,bid⟩ := policy q hq i eq
    obtain ⟨v,hv,rfl⟩ := ready.find member
    obtain ⟨e,he,own,_,_⟩ := ready.members hv
    obtain ⟨⟨_,va⟩,_⟩ := ready.refs e he
    obtain ⟨row,lk,px,py⟩ := (va.rows t v own).2.2
    have id := (ready.base_id hv).symm.trans bid
    exact ⟨row,id ▸ lk,px,py⟩)
  have both := same_marshal (a:=a) (b:=a) (ca:=ca) (la:=ca) (ra:=ca) (cb:=ca) (lb:=la) (rb:=ra) (s:=s) (t:=s) rfl reuse L
  obtain ⟨eq,hd,bs⟩ := both
  obtain ⟨regs,heap⟩ := Memory.mk.inj eq
  have startMem : memory start=((memory pack.state).set 0 (.ptr (locate es p))).set 1 pack.head := rfl
  have r9 : (memory start).regs 9=.ptr dir := by
    rw [startMem]
    simpa [Memory.set,Function.update,memory] using (congrFun regs.symm (9 : Fin 10)).trans ((congrFun dec.registers (9 : Fin 10)).trans ready.roots.current)
  have he : ((standard a ca).marshalUsing s reuse L).state.heap=(memory start).heap := heap
  refine ⟨dir,l,r,A,B,es,xs,?_,rfl,rfl,fun q hq => he ▸ dec.spare q hq 5 (by decide) (by decide)⟩
  change Input (memory s) (memory start) xs pack.bases I dir l r A B es d p L
  refine ⟨ready,cover,dec.values,dec.bases.trans bs,he ▸ dec.chain,he ▸ dec.old,dec.fresh,he ▸ dec.size,he ▸ dec.cover,?_,?_,r9⟩
  · simp [startMem,Memory.set,Function.update]
  · simpa [startMem,Memory.set,pack] using (dec.head_eq.trans hd).symm

theorem input {s : (withCode a).State} {I loc bs} (state : Rep s I loc bs) (d : Bool) (p : Point)
    (L : List Point) (reuse : Point → Option ℕ) (policy : ∀ q∈L,∀ i,reuse q=some i → bs.owns I q i) :
    let pack := (P).marshalUsing s reuse L
    let start := (P).start pack.state (if d then ra else la) (.ptr (loc.locate p)) pack.head
    ∃ dir l r A B es xs, Input (memory s) (memory start) xs pack.bases I dir l r A B es d p L ∧
      bs=basesOf A B ∧ loc.locate=locate es := by
  obtain ⟨dir,l,r,A,B,es,xs,data,bas,loc_,_⟩ := input_blank (ca:=ca) (la:=la) (ra:=ra) state d p L reuse policy
  exact ⟨dir,l,r,A,B,es,xs,data,bas,loc_⟩

theorem input_base {s : (withCode a).State} {I dir l r A B es d p x reuse}
    (data : Input (memory s) s' [x] ((P).marshalUsing s reuse [p]).bases I dir l r A B es d p [p])
    (policy : ∀ i,reuse p=some i → (basesOf A B).owns I p i) : x.base∉[dir,l,r] := by
  intro hdr
  have list := data.bases
  cases eq : reuse p with
  | none =>
    change [(x.point,x.base)]=((P).marshalUsing s reuse [p]).bases at list
    simp only [Program.marshalUsing,eq] at list
    have fresh := (Prod.mk.inj (List.cons.inj list).1).2
    have at_ : x.base∈s.heap.keys := Retained.root_live data.ready hdr
    exact fresh_not_mem s (fresh ▸ at_)
  | some id =>
    have same : x.base=id := by simpa [Program.marshalUsing,eq,State.fresh] using congrArg (fun xs : List (Point×ℕ) => xs.head?.map Prod.snd) list
    obtain ⟨t,hp,bid⟩ := policy id eq
    obtain ⟨v,hv,rfl⟩ := data.ready.find hp
    have vb := (data.ready.base_id hv).symm.trans (bid.trans same.symm)
    exact data.ready.reserved hdr (List.mem_append_right _ (vb ▸ List.mem_map_of_mem (f:=Cell.base) (Retained.side_in (d:=t) hv)))

end DCH.Merger.Physical.Native
