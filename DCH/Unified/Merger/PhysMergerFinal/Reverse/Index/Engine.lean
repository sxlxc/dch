module
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Index.Children
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Index.GapFire
public import DCH.Unified.Merger.TwoPhaseEngine.ClippedSetupBase
public import DCH.Unified.Merger.TwoPhaseEngine.RouteMaintenance
public import DCH.Unified.Merger.TwoPhaseEngine.ChildOrigins
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Reverse.Index
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion CertRefine
open DCH.Unified.JoinDelete Cleanup

open Refine MergerCharges
open FingerTree24Mut (Step)

variable {S T U : Finset Point} {H : Finset Shortcut} {W : EdgeWindows S U}
  {x : Data} {sd : Bool} {τ : Params} {s t u : State} {g f base : Heap} {w : Word}
  {n k limit m fuel : ℕ} {j : Refine.Job S T H} {js : List (Refine.Job S T H)}
  {done : List SiteData}

def swapAfter : Code := .seq (main (port 27)) gapFire (swapTop.bank (R_win+R_tp))
def body : Code := .seq (main (port 27)) (popProbe.bank (R_win+R_tp))
  (ifEq (main (port 0)) (main (slot (arg 8))) (.skip _ _) swapAfter)

def indexed : Refine.Code :=
  repeatWhileNeq (main (port 0)) (main (slot (arg 9))) (main (port 27)) body

theorem close_body (a : Scratch) (go : popProbe.Runs s t (k+64) limit)
    (eq : t.reg (port 0) = t.reg (slot (arg 8))) :
    body.Runs (packed s a) (packed t a) (k+66) limit := by
  have e : (packed t a).reg (main (port 0)) = (packed t a).reg (main (slot (arg 8))) := by
    simp [packed,main,eq]
  have last := ifEq_true (Q:=swapAfter) e (Routine.skip_runs _)
  exact (Routine.seq_runs _ (popProbe.bank_runs a go) last).mono le_rfl
    (max_le le_rfl (max_le go.output_size go.output_size))

theorem split_body {v : State} (a b : Scratch) (go : popProbe.Runs s t (k+64) limit)
    (ne : t.reg (port 0) ≠ t.reg (slot (arg 8)))
    (fire : gapFire.Runs (packed t a) (packed u b) (3+shotFee n) t.size)
    (swap : swapTop.Runs u v 9 u.size) :
    body.Runs (packed s a) (packed v b) (k+79+shotFee n) limit := by
  have e : (packed t a).reg (main (port 0)) ≠ (packed t a).reg (main (slot (arg 8))) := by
    simp [packed,main,ne]
  have both : swapAfter.Runs (packed t a) (packed v b) (3+shotFee n+1+9) t.size :=
    (Routine.seq_runs _ fire (swapTop.bank_runs b swap)).mono le_rfl (max_le le_rfl fire.output_size)
  have last := ifEq_false (P:=.skip _ _) e both
  exact (Routine.seq_runs _ (popProbe.bank_runs a go) last).mono (by omega)
    (max_le le_rfl (max_le go.output_size go.output_size))

theorem enter {a b : Scratch} {n' : ℕ} (src : Source x sd τ s j w g n)
    (body : body.Runs (packed s a) (packed t b) n' limit) :
    LoopRunsTo indexed (packed s a) (packed t b) (n'+2) limit := by
  have ne : (packed s a).reg (main (port 0)) ≠ (packed s a).reg (main (slot (arg 9))) := by
    have z : s.reg (slot (arg 9)) = .nil := src.zero
    simp [packed,main,z,src.head]
  exact (whileNeq_step_to ne body).mono le_rfl (max_le (max_le body.input_size le_rfl)
    body.output_size)


structure Engine (x : Data) (sd : Bool) (τ : Params) (S T : Finset Point)
    (H : Finset Shortcut) (f base : Heap) (m limit : ℕ) : Prop where
  inc : Seed.Contains f base
  cap : peak base m ≤ limit
  lane : LaneAccess x sd f τ S
  outer : LaneAccess x (!sd) f τ T
  gp : GeneralPosition (S ∪ T : Finset Point)
  dis : Disjoint S T
  path : ∃ loc : Point → Loc, (∀ z ∈ ClippedChain T H, loc z ∈ x.lane (!sd)) ∧
    Wing.Path true T H τ f loc
  surf : Wing.ClippedSurface x (!sd) f τ T H
  signs : Wing.ClippedSigns f x (!sd) τ

def Good (x : Data) (sd : Bool) (τ : Params) (f base : Heap) (m : ℕ) :
    Refine.Context S T H := fun s js done fuel =>
  LiveJobs x sd τ f base m (discretize T H) (UpperChain (discretize T H)) s js done fuel ∧
    Second.Bracketed x sd τ s js ∧ Table x sd τ f js

theorem Engine.layout (e : Engine x sd τ S T H f base m limit)
    (pre : Good x sd τ f base m s js done fuel) :
    Refine.Layout base s js done ∧ s.size ≤ limit :=
  ⟨pre.1.layout.1,pre.1.layout.2.trans e.cap⟩

def Turn (x : Data) (sd : Bool) (W : EdgeWindows S U) (τ : Params) (P : Refine.Context S T H) (limit : ℕ)
    (s : State) (a : Scratch) (js : List (Refine.Job S T H)) (done : List SiteData) (fuel : ℕ) :=
  ∃ t b more acc rest cost k, P t more acc rest ∧ probes more < probes js ∧
    LoopRunsTo indexed (packed s a) (packed t b) cost limit ∧ Fixed s t ∧
    TreeBill (reserve js done) (reserve more acc) k opFee ∧
    cost + Wing.C_clip_step * rest ≤ k + stepFee + Wing.C_clip_step * fuel ∧
      Rebuild W τ js done more acc ∧
      (ReadyNames x sd js → References x sd done → ReadyNames x sd more ∧ References x sd acc)

private theorem ray_bill {m : ℕ} (h : m ≤ fuel) :
    k + 79 + shotFee m + 2 + Wing.C_clip_step * (fuel-m) ≤ k + stepFee + Wing.C_clip_step * fuel := by
  have eq := congrArg (Wing.C_clip_step * ·) (Nat.add_sub_of_le h)
  simp only [stepFee,shotFee,Nat.mul_add] at eq ⊢
  omega


theorem Engine.advance (e : Engine x sd τ S T H f base m limit)
    (W : EdgeWindows S (discretize T H))
    (pre : Good x sd τ f base m s (j::js) done fuel) (a : Scratch) :
    Turn x sd W τ (Good x sd τ f base m) limit s a (j::js) done fuel := by
  obtain ⟨live,cur,tab⟩ := pre
  obtain ⟨roof,above⟩ := live.1.2.2.1 _ List.mem_cons_self
  obtain ⟨le,⟨q⟩,w,g,n,src⟩ := live.ready e.inc e.lane
  have cap := le.trans e.cap
  obtain ⟨t,k,sites,go,pay,ans⟩ := src.dispatch q
  rcases ans with ⟨y,stop,rfl,parked,hit⟩|⟨i,l,r,free,fork,rfl,ne,ori⟩
  · have step := enter src (Index.close_body a go hit)
    refine ⟨t,a,js,y::done,fuel,_,k,
      ⟨live.pause go parked,cur.pause live.layout.1 parked,fun j m => tab j (.tail _ m)⟩,?_,
      step.mono le_rfl cap,?_,bill_step pay ?_,?_,rebuild_pause stop src parked ⟨roof,above⟩,?_⟩
    · simp only [probes,List.map_cons,List.sum_cons,Refine.Job.budget,probeBudget];omega
    · intro i hi
      have ne : i ≠ arg 3 := fun e => (by decide : ¬10 ≤ (arg 3).val) (e ▸ hi)
      rw [parked.1,Function.update_of_ne ne,Phase.ready_fixed _ _ _ hi]
    · simp [Refine.reserve,archiveReserve];omega
    · unfold stepFee;omega
    intro names zs
    exact ⟨fun _ m => names _ (.tail _ m),List.forall_mem_cons.mpr
      ⟨parked.refs (names _ List.mem_cons_self),zs⟩⟩
  obtain ⟨c,fits,dec⟩ := fork.resolve src free W roof above
  have sub : Seed.Contains f (g.erase j.z.addr) := fun _ _ rd =>
    fork.interior live.layout.1 _ _ (e.inc _ _ rd)
  obtain ⟨_,mem,path⟩ := e.path
  obtain ⟨win,p,d,start⟩ := live.launch e.inc e.lane e.outer path mem fork free fits
  have pending := live.1.2.2.2.1 _ List.mem_cons_self
  obtain ⟨a1,a2⟩ := fork.setup_base pending e.lane sub free fits
  obtain ⟨el,er⟩ := fork.ends pending e.lane sub free
  obtain ⟨_,_,_,branch,_⟩ := id fork
  have pair : Wing.GapPair x (!sd) τ f t.heap c l r win :=
    ⟨e.surf,e.signs,fun _ _ rd => branch.sub _ _ (sub _ _ rd),start.wings,start.edge,
      start.bracket,a1,a2,el,er,branch.left,branch.right,branch.separate⟩
  have ml := start.slice (show win.l ∈ win.all by simp [Window.all,ColumnRay.Window.left])
  have mr := start.slice (show win.r ∈ win.all by simp [Window.all,ColumnRay.Window.right])
  have at_ : Stored t.heap (l.bound true).vertex.cache (.ptr win.l.cache) (.ptr win.r.cache) := by
    obtain ⟨_,_,_,br,_⟩ := id fork
    obtain ⟨_,hi,cache,ev,_⟩ := br.geometry free src.rows src.points
    have hit : Exact.Bracket τ win (j.z.inner[i].eval τ) := by
      rw [ev,←fits.1];exact start.bracket
    obtain ⟨row,rd,a,b⟩ := tab j List.mem_cons_self _ (List.getElem_mem hi)
      win ml mr start.edge hit
    rw [cache]
    exact ⟨row,br.sub _ _ (sub _ _ rd),a,b⟩
  obtain ⟨v,b,fire,reg,out,guards,y,z,west,east,my,mz,yl,zr,ly,lz,wy,wz,h₁,h₂⟩ :=
    gapFire_runs fork a at_ pair ml mr
  obtain ⟨u,swap,pos,keep,link,tail⟩ := fork.exchange_runs reg out
  obtain ⟨bound,next,more⟩ := children live cur e.inc e.lane e.outer e.gp e.dis
    src go fork free fits reg fire.output_size out west east my mz guards ly lz wy wz swap pos keep
  have step := enter src (Index.split_body a b go ne fire swap)
  refine ⟨u,b,_,_,_,_,k,⟨next,more,tab.children fork west east _⟩,?_,
    step.mono le_rfl cap,?_,bill_step pay ?_,ray_bill bound,
    rebuild_split free fits ⟨src.ord,roof,above⟩,?_⟩
  · simp only [probes,List.map_cons,List.sum_cons]
    change probeBudget S c.origin.1 j.d.point.1 + (probeBudget S j.a.point.1 c.origin.1 + _) < _
    omega
  · obtain ⟨_,pop,held,_⟩ := fork
    intro i hi
    have same : saved v = saved t := by funext j;exact congrFun reg (slot j)
    rw [keep,same,held,pop,Phase.ready_fixed _ _ _ hi]
  · simp only [Refine.reserve,archiveReserve,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      westJob,eastJob,yl,zr]
    omega
  intro names sites
  obtain ⟨left,right⟩ := fork.refs west east (names _ List.mem_cons_self)
    (fork.here ori west east) h₁ h₂
  refine ⟨?_,sites⟩
  intro j m
  rcases List.mem_cons.mp m with rfl|m
  · exact right
  rcases List.mem_cons.mp m with rfl|m
  · exact left
  exact names _ (.tail _ m)

end DCH.Unified.Merger.PhysMergerFinal.Start.Reverse.Index
