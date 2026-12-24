module
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Write
import Mathlib.Tactic

/-! The reverse-sheet tag selects zero, one or both contacts independently of geometric data. -/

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

def inspect : Step R_tp 10 := .seqList [
  .read (port 0) 2 (port 1),.read (port 0) 7 (port 2),.read (port 0) 8 (port 3)]
def both : Machine := .seq (port 27) (issue true) (issue false)
def choose : Machine :=
  ifEq (port 1) (port 2) (ifEq (port 3) nilReg both
    (ifEq (port 3) (port 1) (issue false) (issue true))) (.skip _ _)
def dispatch : Machine := .seq (port 27) (inspect.toRoutine (port 27)) choose

theorem inspect_runs (cur : s.reg (port 0) = .ptr i) (row : s.heap.lookup i = some r) :
    ∃ v, (inspect.toRoutine (port 27)).Runs s v 5 s.size ∧ v.heap = s.heap ∧
      saved v = saved s ∧ v.reg (port 0) = .ptr i ∧ v.reg (port 1) = r 2 ∧
      v.reg (port 2) = r 7 ∧ v.reg (port 3) = r 8 := by
  let v := ((s.put (port 1) (r 2)).put (port 2) (r 7)).put (port 3) (r 8)
  have ex : inspect.exec s = some v := by
    simp +decide [inspect,Step.seqList,Step.exec,Store.put,cur,row,v]
  refine ⟨_,(Step.sound _ _ ex).1,rfl,?_,?_⟩
  · funext k;simp [reg_saved,v,Store.put,apart]
  simp +decide [v,Store.put,cur]

variable {band : SiteBand (oldInner w τ) (edited w τ) (family w τ)} {next : Word}

theorem choose_runs
    (ctx : Nonempty (Stage2Input τ (frontSource w.post)))
    (rep : Second.Repaired bands) (mem : band ∈ bands)
    (inc : Contains w.ext base)
    (a : Buffer w τ base s marks) (nil : s.reg nilReg = .nil)
    (cur : s.reg (port 0) = .ptr en.addr) (row : base.lookup en.addr = some (en.row next))
    (read : s.reg (port 1) = en.row next 2 ∧ s.reg (port 2) = en.row next 7 ∧
      s.reg (port 3) = en.row next 8)
    (live : Entry.live w.data (!b) base en) (nd : en.ids.Nodup)
    (fit : Fits τ band en) (search : Bool → Update.Query) :
    ∃ t, choose.Runs s t 150 (s.size+4) ∧ Keep s t ∧ t.reg (port 0) = .ptr en.addr ∧
      Buffer w τ base t ((ends band).reverse ++ marks) := by
  obtain ⟨_,low,gap,high_⟩ := rep.tiling.restrictions _ mem
  have L : band.lo ∈ Set.Icc rep.lo rep.hi := ⟨low,gap.le.trans high_⟩
  have R : band.hi ∈ Set.Icc rep.lo rep.hi := ⟨low.trans gap.le,high_⟩
  obtain ⟨one,two,three⟩ := read
  cases fit with
  | normal =>
    have ne : s.reg (port 1) ≠ s.reg (port 2) := by rw [one,two];exact Word.noConfusion
    exact ⟨s,(ifEq_false ne (Routine.skip_runs _)).mono (by decide) (by omega),
      fun _ _ => rfl,cur,a⟩
  | @cuts l r z =>
    have diff : z.addr ≠ z.lo.addr := fun eq => (List.nodup_cons.mp nd).1
      (show z.addr ∈ z.ids.tail by rw [eq];exact List.mem_cons_self)
    have ne : s.reg (port 1) ≠ s.reg (port 2) :=
      fun eq => diff (Word.ptr.inj (two.symm.trans (eq.symm.trans one)))
    exact ⟨s,(ifEq_false ne (Routine.skip_runs _)).mono (by decide) (by omega),
      fun _ _ => rfl,cur,a⟩
  | whole lo hi =>
    have same := one.trans two.symm
    have zero := three.trans nil.symm
    obtain ⟨v,r,sv,ptr,out⟩ := issue_runs ctx rep R inc a cur row rfl live.2 hi (search false)
    obtain ⟨t,r',sv',ptr',out'⟩ := issue_runs ctx rep L inc out (ptr.trans cur) row rfl live.1 lo
      (search true)
    have le : v.size ≤ s.size+2 := r.output_size
    have rr : both.Runs s t 143 (s.size+4) :=
      (Routine.seq_runs _ r r').mono le_rfl (by omega)
    exact ⟨_,(ifEq_true same (ifEq_true zero rr)).mono (by decide) (by omega),sv.trans sv',
      ptr'.trans (ptr.trans cur),out'⟩
  | @left e b j c lo =>
    have same := one.trans two.symm
    have nonzero : s.reg (port 3) ≠ s.reg nilReg := by rw [three,nil];exact Word.noConfusion
    have match_ := three.trans one.symm
    obtain ⟨v,r,sv,ptr,out⟩ := issue_runs ctx rep L inc a cur row rfl live.1 lo (search true)
    exact ⟨_,(ifEq_true same (ifEq_false nonzero (ifEq_true match_ r))).mono
      (by decide) (by omega),sv,ptr.trans cur,out⟩
  | @right a' f i cut hi ok =>
    have same := one.trans two.symm
    have nonzero : s.reg (port 3) ≠ s.reg nilReg := by rw [three,nil];exact Word.noConfusion
    have mismatch : s.reg (port 3) ≠ s.reg (port 1) := by
      intro eq
      have hit : i = cut.addr := Word.ptr.inj (three.symm.trans (eq.trans one))
      exact (List.nodup_cons.mp nd).1 (hit.symm ▸ List.mem_cons_self)
    obtain ⟨v,r,sv,ptr,out⟩ := issue_runs ctx rep R inc a cur row rfl live.2 ok (search false)
    exact ⟨_,(ifEq_true same (ifEq_false nonzero (ifEq_false mismatch r))).mono
      (by decide) (by omega),sv,ptr.trans cur,out⟩

def advance : Step R_tp 10 := .read (port 0) 1 (port 0)
def round : Machine := .seq (port 27) dispatch (advance.toRoutine (port 27))

theorem round_runs
    (ctx : Nonempty (Stage2Input τ (frontSource w.post)))
    (rep : Second.Repaired bands) (mem : band ∈ bands)
    (inc : Contains w.ext base)
    (a : Buffer w τ base s marks) (nil : s.reg nilReg = .nil)
    (cur : s.reg (port 0) = .ptr en.addr) (row : base.lookup en.addr = some (en.row next))
    (live : Entry.live w.data (!b) base en) (nd : en.ids.Nodup)
    (fit : Fits τ band en) (search : Bool → Update.Query) :
    ∃ t, round.Runs s t 160 (s.size+4) ∧ Keep s t ∧ t.reg (port 0) = next ∧
      Buffer w τ base t ((ends band).reverse ++ marks) := by
  obtain ⟨v,r,hp,sv,ptr,tags⟩ := inspect_runs cur (a.release _ _ row)
  have zero : v.reg nilReg = .nil := (congrFun sv (arg 9)).trans nil
  obtain ⟨u,p,bk,pt,emit⟩ := choose_runs ctx rep mem inc (a.move hp sv) zero ptr row tags live nd fit search
  let t := u.put (port 0) next
  have link : en.row next 1 = next := by cases en <;> rfl
  have ex : advance.exec u = some t := by simp [advance,Step.exec,pt,emit.release _ _ row,link,t]
  have last : (advance.toRoutine (port 27)).Runs u t 1 u.size := (Step.sound _ _ ex).1
  have size : v.size = s.size := congrArg (fun h : Heap => h.keys.card) hp
  have cap : u.size ≤ v.size + 4 := p.output_size
  have bank : saved t = saved u := by funext j;simp [reg_saved,t,Store.put,apart]
  refine ⟨_,(Routine.seq_runs _ (Routine.seq_runs _ r p) last).mono (by decide) (by omega),?_,
    by simp [t,Store.put],emit.move rfl bank⟩
  exact fun j n => (congrFun bank j).trans ((bk _ n).trans (congrFun sv _))


end DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
