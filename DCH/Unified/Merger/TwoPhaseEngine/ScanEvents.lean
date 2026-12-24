module
public import DCH.Unified.Merger.TwoPhaseEngine.ScanFetch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}

open Contact GuardWindowBridge Schedule
variable {a b : State} {east : Bool} {e f : EdgeEquality S T H} {events : List Event}

def submitContact (east : Bool) : TripleCode :=
  .seq (primary (port 27)) (fetchQuery east) (((issue east).bank R_tp).bank R_tp)

def submitBoth : TripleCode :=
  .seq (primary (port 27)) (submitContact false) (submitContact true)

def Logged (x : Data) (sd : Bool) (h : Heap) (τ : Params) (east : Bool)
    (e : EdgeEquality S T H) (bank s t : State) (events : List Event) (d : Event) :=
  ∃ q v, Contact.Result h east τ (x.lane sd) (x.lane (!sd)) T e bank q ∧
    v.heap = s.heap ∧ saved v = saved s ∧ Issued v t east q events d

theorem Logged.column {d : Event} (out : Logged x sd h τ east e a s t events d) :
    d.query.z.denomNeZero τ ∧ d.query.z.evalX τ = e.point.1 := by
  obtain ⟨_,_,r,_,_,ok⟩ := out
  rw [ok.symbolic]
  exact r.column

theorem submitContact_runs (s : State) (search : Update.Query) (log : Log s.heap events)
    (head : saved s (Emit.source 3) = headE events)
    (lanes : ∀ b, SpineFront.LaneRows h b (x.lane b)) (inc : Seed.Contains h s.heap)
    (found : Contact.Found x sd h τ east e (if east then b else a)) :
    ∃ t d, (submitContact east).Runs (held s a b) (held t a b) 85 (s.size+2) ∧
      Logged x sd h τ east e (if east then b else a) s t events d := by
  obtain ⟨q,r⟩ := found
  obtain ⟨v,one,data,hp,bank⟩ := fetchQuery_runs (a:=a) (b:=b) (east:=east) s r.bank
  obtain ⟨src,dst⟩ := r.nodes (lanes sd) (lanes (!sd))
  obtain ⟨t,two,_,out⟩ := issue_runs (s:=v) search (hp.symm ▸ log)
    ((congrFun bank _).trans head) r.ready (by rw [hp];exact inc) data src dst
  have size : v.size = s.size := congrArg (fun g : Heap => g.keys.card) hp
  have fire := (((issue east).bank R_tp).bank_runs b.reg ((issue east).bank_runs a.reg two))
  exact ⟨_,_,(Routine.seq_runs _ one fire).mono le_rfl (by omega),q,v,r,hp,bank,out⟩

theorem submitBoth_runs (s : State) (search : Bool → Update.Query) (log : Log s.heap events)
    (head : saved s (Emit.source 3) = headE events)
    (lanes : ∀ b, SpineFront.LaneRows h b (x.lane b)) (inc : Seed.Contains h s.heap)
    (left : Contact.Found x sd h τ false e a) (right : Contact.Found x sd h τ true f b) :
    ∃ t u d p, submitBoth.Runs (held s a b) (held u a b) 171 (s.size+4) ∧
      SweepAudit submitBoth (held s a b) (held u a b) 171 (s.size+4) ∧
      Logged x sd h τ false e a s t events d ∧ Logged x sd h τ true f b t u (d::events) p ∧
      Log u.heap (p::d::events) ∧ saved u (Emit.source 3) = headE (p::d::events) ∧
      Seed.Contains s.heap u.heap := by
  obtain ⟨t,d,one,west⟩ := submitContact_runs (a:=a) (b:=b) (east:=false)
    s (search false) log head lanes inc left
  obtain ⟨_,v,_,hp,_,o⟩ := id west
  have keep : Seed.Contains s.heap t.heap := hp ▸ o.frame
  obtain ⟨u,p,two,east⟩ := submitContact_runs (a:=a) (b:=b) (east:=true)
    t (search true) o.log o.next lanes (fun _ _ rd => keep _ _ (inc _ _ rd)) right
  have size : t.size ≤ s.size + 2 := one.output_size
  have go : submitBoth.Runs (held s a b) (held u a b) 171 (s.size+4) :=
    (Routine.seq_runs _ one two).mono le_rfl (by omega)
  obtain ⟨_,w,_,eq,_,last⟩ := id east
  have after_ : Seed.Contains t.heap u.heap := eq ▸ last.frame
  exact ⟨_,_,_,_,go,sweep_audit go,west,
    east,last.log,last.next,fun _ _ rd => after_ _ _ (keep _ _ rd)⟩

end DCH.Unified.Merger.TwoPhaseEngine.Refine
