module
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Fetch
import Mathlib.Tactic

/-! A fresh divider and one ticket are allocated for every discovered contact. The active header register is preserved. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open DCH.Unified.JoinDelete
open Fusion
open Reverse (Entry Sheet Links Fits EventAt)
open Launch (oldInner edited family)
open CertRefine.Seed (Contains)
open GuardWindowBridge Schedule DisjointCoreBack
open FingerTree24Mut (Step)
open Contact (firstNode lastNode far separator divider)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory}
  {w : Work root I J K G u b flip p xs h f src out} {τ : Params}
  {x : Data} {sd : Bool} {base g g' : Heap} {east : Bool} {s t v : State}
  {es ys : List Entry} {en : Entry} {events old news : List Event} {item : Event}
  {q : Exact.Query} {j : BandJob} {z : BoundRec}
  {bands : List (SiteBand (oldInner w τ) (edited w τ) (family w τ))}
  {e : EventAt w τ}
variable {marks rest : List (Bool × EventAt w τ)} {change : Bool → Update.Query}
  {r : TieBookWrapper.Row} {i : ℕ}

open Refine (eventRows)

def write : Step R_tp 10 := .seqList [
  .const 1 (port 22),.alloc (port 23),.write (port 23) 0 (port 22),
  .write (port 23) 1 (port 16),.write (port 23) 2 (port 17),
  .write (port 23) 3 (port 18),.write (port 23) 4 (port 19),
  .alloc (port 24),.write (port 24) 0 (port 20),.write (port 24) 1 (port 21),
  .write (port 24) 2 (port 23),.write (port 24) 3 token,
  .write (port 24) 8 (port 20),.write (port 24) 9 (port 21),.copy (port 24) token]

theorem write_runs (ports : Ports s east q) (search : Update.Query) :
    ∃ v, ∃ item : Event, (write.toRoutine (port 27)).Runs s v 40 (s.size+2) ∧
      Keep s v ∧ v.reg token = .ptr item.slot ∧ v.reg (port 0) = s.reg (port 0) ∧
      v.heap = (s.heap.insert item.query.sep (divider q)).insert item.slot item.row ∧
      item.query.z = separator q ∧ item.row = fields east q item.query.sep (s.reg token) ∧
      item.query.sep ∉ s.heap ∧ item.slot ∉ s.heap.insert item.query.sep (divider q) := by
  let i := s.heap.keys.sup Nat.succ
  let g := s.heap.insert i (divider q)
  let j := g.keys.sup Nat.succ
  let item : Event := ⟨j,fields east q i (s.reg token),{search with z := separator q,sep := i}⟩
  let t := (((s.put (port 22) (.scalar 1)).put (port 23) (.ptr i)).put (port 24) (.ptr j)).put
    token (.ptr j)
  let v : State := ⟨t.reg,g.insert j item.row⟩
  obtain ⟨⟨a,b,c,d⟩,e,f⟩ := ports
  have box : Function.update (Function.update (Function.update (Function.update
      (Function.update (fun _ : Fin 10 => Word.nil) 0 (.scalar 1)) 1 (.ptr q.a.cache))
        2 (.ptr q.b.cache)) 3 (.ptr q.c.cache)) 4 (.ptr q.d.cache) = divider q := by
    funext k;fin_cases k <;> rfl
  have ex : write.exec s = some v := by
    simp +decide [write,Step.exec,Step.seqList,Store.put,a,b,c,d,e,f,v,t,g,item,j,i,box]
    congr 1;funext x;fin_cases x <;> rfl
  refine ⟨v,item,(Step.sound _ _ ex).1.mono (by decide) le_rfl,?_,
    by simp [v,t,item,Store.put],by simp +decide [v,t,Store.put,token],
    rfl,rfl,rfl,FingerTree24Mut.fresh_notMem_heap _,FingerTree24Mut.fresh_notMem_heap _⟩
  intro m diff
  simp only [v,t,reg_saved,Store.put,token,Function.update_of_ne (slots_ne
    (show m.val ≠ (Emit.source 3).val from fun eq => diff (Fin.ext eq))),Function.update_of_ne (apart _ _)]

def Buffer (w : Work root I J K G u b flip p xs h f src out) (τ : Params)
    (base : Heap) (s : State) (marks : List (Bool × EventAt w τ)) :=
  ∃ events, s.reg token = headE events ∧ Region s.heap base (ids events) ∧ Chain s.heap events ∧
    List.Forall₂ (Stamped w τ s.heap) marks events

theorem stamps_move (a : List.Forall₂ (Stamped w τ g) marks events)
    (keep : ∀ i ∈ dividers events, ∀ r, g.lookup i = some r → g'.lookup i = some r) :
    List.Forall₂ (Stamped w τ g') marks events := by
  induction a with
  | nil => exact .nil
  | cons first _ ih =>
    obtain ⟨q,found_,row,sym,rd⟩ := first
    exact .cons ⟨q,found_,row,sym,keep _ List.mem_cons_self _ rd⟩
      (ih (fun _ m => keep _ (.tail _ m)))

theorem Buffer.move (a : Buffer w τ base s marks) (heap : v.heap = s.heap)
    (sv : saved v = saved s) : Buffer w τ base v marks := by
  have tok : v.reg token = s.reg token := congrFun sv _
  unfold Buffer
  rw [heap,tok]
  exact a

theorem Buffer.release (a : Buffer w τ base s marks) : Contains base s.heap := by
  obtain ⟨_,_,reg,_⟩ := a
  exact reg.keep

theorem Buffer.write (a : Buffer w τ base s marks) (ports : Ports s east q)
    (ok : Found w τ east e q) (search : Update.Query) :
    ∃ v, (write.toRoutine (port 27)).Runs s v 40 (s.size+2) ∧
      Keep s v ∧ v.reg (port 0) = s.reg (port 0) ∧
      Buffer w τ base v ((east,e)::marks) := by
  obtain ⟨v,it,go,sv,tok,cur,hp,sym,row,sp,free⟩ := write_runs ports search
  obtain ⟨events,ptr,reg,chain,st⟩ := a
  have inc : Contains s.heap v.heap := by
    rw [hp]
    exact fun _ _ r => Divide.include_insert free _ _ _ (Divide.include_insert sp _ _ _ r)
  refine ⟨v,go,sv,cur,it::events,tok,by rw [hp];exact (reg.insert sp _).insert free _,
    ⟨by rw [hp];exact Finmap.lookup_insert _,by rw [row];rfl,by rw [row,←ptr];rfl,?_⟩,
    .cons ⟨q,ok,?_,sym,?_⟩ (stamps_move st (fun i _ => inc i))⟩
  · apply chain.move
    intro i m
    obtain ⟨_,rd⟩ := Finmap.mem_iff.mp ((reg.domain _).mpr (.inl m))
    exact (inc _ _ rd).trans rd.symm
  · rw [row];rfl
  rw [hp]
  exact Divide.include_insert free _ _ _ (Finmap.lookup_insert _)

def issue (east : Bool) : Machine :=
  .seq (port 27) ((fetch east).toRoutine (port 27)) (write.toRoutine (port 27))

theorem issue_runs
    (ctx : Nonempty (Stage2Input τ (frontSource w.post)))
    (rep : Second.Repaired bands) (mem : e.point.1 ∈ Set.Icc rep.lo rep.hi)
    (inc : Contains w.ext base)
    (a : Buffer w τ base s marks)
    (cur : s.reg (port 0) = .ptr i) (row : base.lookup i = some r)
    (at_ : r (edgeSlot east) = .ptr z.addr)
    (anchor : Decode.Anchor w.data (!b) base east z)
    (faces : Reverse.Faces τ east z e) (search : Update.Query) :
    ∃ t, (issue east).Runs s t 71 (s.size+2) ∧ Keep s t ∧
      t.reg (port 0) = s.reg (port 0) ∧ Buffer w τ base t ((!east,e)::marks) := by
  have sub : Contains w.ext s.heap := fun _ _ rd => a.release _ _ (inc _ _ rd)
  obtain ⟨q,read,hit⟩ := found ctx rep mem (Reverse.keep_anchor anchor a.release) faces sub
  have first : (if east then q.a else q.b) ∈ w.data.lane (!b) := by
    cases east;exact hit.first.2;exact hit.first.1
  have second : (if east then q.d else q.c) ∈ w.data.lane b := by
    cases east;exact hit.second.1;exact hit.second.2
  have reverse : Found w τ (!east) e q :=
    ⟨loaded _,hit.ready,hit.first,hit.second,hit.left,hit.right,hit.facing,hit.along,hit.exact⟩
  obtain ⟨v,fetch_,hp,sv,ptr,ports⟩ := fetch_runs cur (a.release _ _ row) at_ read
    ((Contact.nodes (w.post.lanes _) first).mono sub)
    ((Contact.nodes (w.post.lanes _) second).mono sub)
  obtain ⟨t,put,bank,pos,out⟩ := (a.move hp sv).write ports reverse search
  have size : v.size = s.size := congrArg (fun h : Heap => h.keys.card) hp
  exact ⟨_,(Routine.seq_runs _ fetch_ put).mono le_rfl (by omega),
    fun _ n => (bank _ n).trans (congrFun sv _),pos.trans ptr,out⟩


end DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
