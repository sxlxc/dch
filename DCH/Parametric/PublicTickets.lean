module

public import DCH.Parametric.NativeTicket
public import DCH.Merger.Machine.PublicLifetime
import Mathlib.Tactic

/-! Widened public merger states retain their caller-supplied tickets.
Every output locator recovers both coordinates and the ticket by the
same constant-length native program, including after a change of owner. -/
@[expose] public section
noncomputable section
namespace DCH.Parametric.Ticket.Native
open PointerMachine RecordFields Merger Merger.Physical Merger.Physical.SharedHandle Merger.Physical.BridgeCode
open scoped Classical
local notation "P" => TwoSource.program

def Tagged (fields : Extra 1) (id : Point→ℕ) (I : Inputs) (bs : Bases) : Prop :=
  ∀d q,q∈I.side d → fields (bs d q) 0=.ptr (id q)

private theorem occupied {s : (P).machine.State} {a p} (ok : (P).pointAt s a=some p) : a∈s.heap.keys := by
  cases h : s.heap.lookup a with
  | none => simp [Program.pointAt,h] at ok
  | some row => exact Finmap.mem_of_lookup_eq_some h

theorem read_visible {s : (P).machine.State} {I loc bs} (rep : Merger.Physical.Native.Rep s I loc bs)
    {fields : Extra 1} {id : Point→ℕ} (tags : Tagged fields id I bs) {q} (mem : q∈I.visible)
    (regs : Fin 5→Word) (arg : regs 0=.ptr (loc.locate q)) :
    let start : Store 5 ((P).machine.fields+1) := ⟨regs,heap fields s.heap⟩
    ∃ target,((code P).code 0).Runs start target 8 start.size ∧ target.heap=start.heap ∧
      target.reg 2=.scalar q.1 ∧ target.reg 3=.scalar q.2 ∧ target.reg 4=.ptr (id q) := by
  obtain ⟨a,⟨d,h,rfl⟩,base⟩ := TwoSource.deref rep mem
  exact read P base (TwoSource.stored rep h) fields (tags _ _ h) regs arg

theorem replace_tagged (s : (P).machine.State) (I : Inputs) (loc : LocatorTable) (bs : Bases)
    (rep : Merger.Physical.Native.Rep s I loc bs) (d : Bool) (p : Point) (L : List Point) (legal : LegalReplace I d p L)
    (reuse : Point → Option ℕ) (policy : ∀q∈L,∀i,reuse q=some i → bs.owns I q i)
    (id : Point→ℕ) (fields : Extra 1) (old : Tagged fields id I bs) :
    let pack := (P).marshalUsing s reuse L
    let first := (P).start pack.state (if d then TwoSource.right else TwoSource.left) (.ptr (loc.locate p)) pack.head
    (∀q i,(q,i)∈pack.bases → fields i 0=.ptr (id q)) →
      ∃ res loc' bs' next,(P).evaluates first res ∧ Merger.Physical.Native.Rep res.state (I.replace d p L) loc' bs' ∧
        (Wide.program P 1).evaluates (state fields first) (Wide.result P next res) ∧
        Tagged next id (I.replace d p L) bs' ∧ res.output=(I.report (I.replace d p L)).map loc'.locate := by
  dsimp only;intro incoming
  obtain ⟨⟨res,ev⟩,post⟩ := TwoSource.replace s I loc bs rep d p L legal reuse policy
  obtain ⟨loc',bs',valid,moved,_,_,out,_,_⟩ := post _ ev
  obtain ⟨next,physical,kept⟩ := TwoSource.replace_fields s I loc bs rep d p L legal reuse policy fields res ev
  obtain ⟨dir,l,r,A,B,es,xs,data,_,_⟩ := Merger.Physical.Native.input (ca:=TwoSource.start)
    (la:=TwoSource.left) (ra:=TwoSource.right) rep d p L reuse policy
  refine ⟨res,loc',bs',next,ev,valid,physical,?_,out⟩
  intro t q hq
  let pack := (P).marshalUsing s reuse L
  have target := occupied (TwoSource.stored valid hq)
  have new (member : q∈L) : next (bs' d q) 0=.ptr (id q) := by
    have hit : q∈xs.map Cell.point := data.source ▸ member
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hit
    have pair : (x.point,x.base)∈pack.bases := data.bases ▸ List.mem_map_of_mem (f:=fun z : Cell => (z.point,z.base)) hx
    have live := (SourceSplice.Chain.hasPayload data.chain hx).2
    obtain ⟨row,lk,_,_⟩ := live
    have here := Finmap.mem_of_lookup_eq_some lk
    have there := occupied (TwoSource.stored valid ((splice_members data.ready.legal d p L legal.present x.point).mpr (.inr member)))
    rw [moved.2 x.point x.base pair] at there ⊢
    rw [kept x.base here there]
    exact incoming _ _ pair
  have surviving (prior : q∈I.side t) (same : t≠d ∨ q≠p) : next (bs' t q) 0=.ptr (id q) := by
    rw [moved.1 t q prior same] at target ⊢
    rw [kept _ (data.ext.keys (occupied (TwoSource.stored rep prior))) target]
    exact old _ _ prior
  by_cases same : t=d
  · subst t
    rcases (splice_members data.ready.legal d p L legal.present q).mp hq with ⟨prior,ne⟩|inside
    · exact surviving prior (.inr ne)
    · exact new inside
  · apply surviving _ (.inl same)
    cases t <;> cases d <;> simp_all [Inputs.side,Inputs.replace,Inputs.write]

private theorem packet_alive (Q : Program) (s : Q.machine.State) (reuse : Point→Option ℕ) (L : List Point)
    (allowed : ∀q∈L,∀i,reuse q=some i → i∈s.heap.keys) :
    ∀q i,(q,i)∈(Q.marshalUsing s reuse L).bases → i∈(Q.marshalUsing s reuse L).state.heap.keys := by
  induction L with
  | nil => simp [Program.marshalUsing]
  | cons q qs ih =>
    intro p i hp
    have tail := ih (fun a ha => allowed a (List.mem_cons_of_mem _ ha))
    cases e : reuse q with
    | none =>
      simp only [Program.marshalUsing,e,List.mem_cons,Prod.mk.injEq] at hp ⊢
      rcases hp with ⟨rfl,rfl⟩|h
      · simp [Program.allocPair,Finmap.mem_keys]
      · have old := tail p i h
        simp [Program.allocPair,Finmap.mem_keys,Finmap.mem_keys.mp old]
    | some j =>
      simp only [Program.marshalUsing,e,List.mem_cons,Prod.mk.injEq] at hp ⊢
      rcases hp with ⟨rfl,rfl⟩|h
      · have old := Merger.Physical.Native.marshal_keys Q s reuse qs (allowed _ List.mem_cons_self _ e)
        simp [Program.allocPair,Finmap.mem_keys,Finmap.mem_keys.mp old]
      · have old := tail p i h
        simp [Program.allocPair,Finmap.mem_keys,Finmap.mem_keys.mp old]

theorem create_tagged (I : Inputs) (legal : I.Legal) (reuse : Point → Option ℕ)
    (id : Point→ℕ) (fields : Extra 1) :
    let a := (P).marshal (P).blank I.left
    let b := (P).marshalUsing a.state reuse I.right
    let first := (P).start b.state (P).createLabel a.head b.head
    (∀q∈I.right,∀i,reuse q=some i → (q,i)∈a.bases) →
    (∀q i,(q,i)∈a.bases++b.bases → fields i 0=.ptr (id q)) →
      ∃ res loc bs next,(P).evaluates first res ∧ Merger.Physical.Native.Rep res.state I loc bs ∧
        (Wide.program P 1).evaluates (state fields first) (Wide.result P next res) ∧
        Tagged next id I bs ∧ res.output=I.visible.map loc.locate := by
  dsimp only;intro policy marked
  obtain ⟨⟨r,ev⟩,post⟩ := TwoSource.create I legal reuse policy
  obtain ⟨loc,bs,valid,idL,idR,report,_,_,_⟩ := post r ev
  obtain ⟨next,wide,kept⟩ := TwoSource.create_fields I legal reuse fields policy r ev
  let a := (P).marshal (P).blank I.left
  let b := (P).marshalUsing a.state reuse I.right
  have leftAlive := packet_alive P (P).blank (fun _ => none) I.left (by simp)
  have rightAlive := packet_alive P a.state reuse I.right (fun q hq i hi => leftAlive q i (policy q hq i hi))
  refine ⟨r,loc,bs,next,ev,valid,wide,?_,report⟩
  intro d q hq
  cases d with
  | false =>
    have mem : q∈a.bases.map Prod.fst := ((P).marshal_points ..) ▸ hq
    obtain ⟨⟨_,i⟩,row,rfl⟩ := List.mem_map.mp mem
    rw [idL _ _ row,kept i (Merger.Physical.Native.marshal_keys P a.state reuse I.right (leftAlive _ _ row))]
    exact marked _ _ (List.mem_append_left _ row)
  | true =>
    have mem : q∈b.bases.map Prod.fst := ((P).marshalUsing_points ..) ▸ hq
    obtain ⟨⟨_,i⟩,row,rfl⟩ := List.mem_map.mp mem
    rw [idR _ _ row,kept i (rightAlive _ _ row)]
    exact marked _ _ (List.mem_append_right _ row)

end DCH.Parametric.Ticket.Native
