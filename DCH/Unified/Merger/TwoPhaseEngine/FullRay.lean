module
public import DCH.Unified.Merger.TwoPhaseEngine.StopField
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Wing
open PointerMachine DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay CertRefine PerturbCmp FingerTree24Mut
open TieBookWrapper (Heap)
open scoped Classical

variable {S T : Finset Point} {G : Finset Shortcut} {c : PointCertificate S T G}
  {x : Data} {f h : Heap} {sd back : Bool} {τ : Params} {j : ColumnRay.Shot}
  {cur guard : Word} {s : State} {vs paid : List Loc} {out : Line}

def fullRay (back : Bool) : Machine :=
  .seq (port 27) ((setStop back false).toRoutine (port 27))
    (.seq (port 27) (guardRay back) ((setStop back true).toRoutine (port 27)))

theorem Route.full_runs (route : Route x sd τ f c (full j) back cur vs paid out)
    (p : Setup x sd τ f c j back) (pr : Present s.heap j back) (inc : Seed.Contains f s.heap)
    (stop : j.stop = if back then j.l else j.r)
    (aim : Exact.Target s j back cur) (atGuard : bankRegs s (guardPort back) = guard) :
    ∃ t k, (fullRay back).Runs s t k s.size ∧ saved t = saved s ∧
      Changes (j.cells back) s.heap t.heap ∧ ColumnRay.Done x sd τ c j back t.heap ∧
      field t.heap j.site.addr 7 = j.startL back guard ∧
      field t.heap j.site.addr 8 = j.startR back guard ∧
      t.heap.lookup j.line.addr = some (lineRow out) ∧ k ≤ C_slice * (paid.length + 4) + 105 := by
  obtain ⟨u,begin_,su,hu⟩ := setStop_runs (j:=j) (back:=back) (restore:=false)
    (z:=j.site) (a:=j.l) (b:=j.r) aim.1 rfl pr.site pr.bound
  have bd : (j.bound back).addr ∈ j.cells back := by simp [Shot.cells]
  have init : Changes (j.cells back) s.heap u.heap := by
    rw [hu];exact .write .refl bd (pr.mem _ bd) _
  have up : Present u.heap (full j) back := by
    rw [hu]
    obtain ⟨_,rd,ln⟩ := pr.line
    exact ⟨(Finmap.lookup_insert_of_ne _ p.apart).trans pr.site,Finmap.lookup_insert _,
      _,(Finmap.lookup_insert_of_ne _ p.other.symm).trans rd,ln⟩
  have setup : Setup x sd τ f c (full j) back := by
    cases p;constructor <;> assumption
  obtain ⟨v,k,shoot,sv,modi,done_,left,right,line,bill⟩ := route.guard_runs setup up
    (init.contains inc p.off) (by rw [Exact.Target,bank_keep su];exact aim)
    ((congrFun (bank_keep su) _).trans atGuard)
  have total : Changes (j.cells back) s.heap v.heap := sequence init modi
  obtain ⟨a,b,rt,l,r,hdr,bound,ln,match_,ori⟩ := done_
  let z := Scan.finished j.site back j.line a b rt
  have addr : (boundary z back).addr = (j.bound back).addr := by cases back <;> rfl
  have pos := (congrFun (bank_keep (sv.trans su)) _).trans aim.1
  obtain ⟨t,finish,st,ht⟩ := setStop_runs (j:=j) (back:=back) (restore:=true)
    (z:=z) (a:=l) (b:=r) pos addr hdr bound
  change v.heap.lookup j.site.addr = some (siteRow z j.p j.q l r j.work) at hdr
  change field v.heap j.site.addr 7 = j.startL back guard at left
  change field v.heap j.site.addr 8 = j.startR back guard at right
  have eq : (if back then l else r) = j.stop := by
    simp [field,hdr,siteRow] at left right
    rw [left,right,stop];cases back <;> rfl
  simp only [ite_true,eq] at ht
  have keep : t.heap.lookup j.site.addr = v.heap.lookup j.site.addr := by
    rw [ht,Finmap.lookup_insert_of_ne _ p.apart]
  have same : t.heap.lookup j.line.addr = v.heap.lookup j.line.addr := by
    rw [ht,Finmap.lookup_insert_of_ne _ p.other.symm]
  have last := (Routine.seq_runs (port 27) shoot finish).mono le_rfl (max_le le_rfl shoot.output_size)
  refine ⟨_,_,(Routine.seq_runs (port 27) begin_ last).mono le_rfl (max_le le_rfl begin_.output_size),
    st.trans (sv.trans su),?_,⟨a,b,rt,l,r,keep.trans hdr,?_,same.trans ln,match_,ori⟩,
    ?_,?_,same.trans line,by omega⟩
  · rw [ht];exact total.write bd (pr.mem _ bd) _
  · rw [ht];exact Finmap.lookup_insert _
  · rw [field,keep];exact left
  rw [field,keep];exact right

end DCH.Unified.Merger.TwoPhaseEngine.Wing
