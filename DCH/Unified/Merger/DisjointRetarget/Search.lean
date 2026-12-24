module
public import DCH.Unified.Merger.TaggedBridgeSearch
public import DCH.Unified.Merger.GuardWindowBridge.Serve
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointRetarget
open PointerMachine HeapFrame DCH.Unified.JoinDelete DCH.Merger DCH.Merger.Physical
open CertRefine GuardWindow GuardWindowBridge
open FingerTree24Mut (Step)
open scoped Classical

namespace Tagged
open Queue PointerBridgeSearch TaggedBridgeSearch PhysMergerImpl MergerBands
open SymbolicBridgeSearch

structure Chains (h : Rows 10) (q : Update.Query) where
  ta : ℕ → Word
  tb : ℕ → Word
  left : PtrChainTagged h q.a ta ⟨q.A,q.jump false⟩
  right : PtrChainTagged h q.b tb ⟨q.B,q.jump true⟩
  divider : SymSepRow h q.sep q.z

def Chains.extend {f g : Rows 10} {q : Update.Query} (a : Chains f q)
    (inc : Seed.Contains f g) : Chains g q := by
  refine ⟨a.ta,a.tb,⟨a.left.toLayout,fun i m => inc _ _ (a.left.nodeRow i m)⟩,
    ⟨a.right.toLayout,fun i m => inc _ _ (a.right.nodeRow i m)⟩,?_⟩
  have point {i p} (r : SymbolicBridgeSearch.TaggedPointRow f i p) : SymbolicBridgeSearch.TaggedPointRow g i p := by
    obtain ⟨v,lk,t⟩ := r
    exact ⟨v,inc _ _ lk,t⟩
  have sep := a.divider
  change SymSepRow g q.sep q.z
  generalize q.z = z at sep ⊢
  cases z with
  | point =>
    obtain ⟨v,lk,u,y,t⟩ := sep
    exact ⟨v,inc _ _ lk,u,y,point t⟩
  | meet =>
    obtain ⟨v,lk,u,y,z,w,t,a,b,c,d⟩ := sep
    exact ⟨v,inc _ _ lk,u,y,z,w,t,point a,point b,point c,point d⟩


open Phase (ticks Hit)
theorem hit_runs {q : Update.Query} {pool : Finset Point} {s : Store PtrRegs 10} {base}
    (a : Repair.Ready q pool ⟨s.reg,base⟩) (p : Chains s.heap q) :
    ∃ t r, ptrBridgeSearchRoutine.Runs s t (ticks r) s.size ∧ t.heap = s.heap ∧ Hit q t r := by
  obtain ⟨r,t,hit,run,heap,left,right,_,_,geom⟩ := ptrBridgeSearchTagged_sound_uniform
    pool q.A q.B q.z q.jump a.ap a.bp a.zp q.a q.b q.sep s
    p.left p.right p.divider _ q.start (Nat.lt_succ_self _) a.u a.v
    a.z a.ul a.uh a.vl a.vh a.valid
  obtain ⟨z,⟨U,V,m,c,ha,hc,l,d,den,i,j,w,h,ok⟩,sound⟩ := (a.valid.and geom).exists
  have valid := (sound m c ha hc l d den h ok).1
  exact ⟨t,r,run,heap,hit,left,right,valid.once,valid.tests,geom⟩


variable {s : Queue.State} {base base' : Rows 10} {pool : Finset Point} {x : Ticket} {next : Word}

theorem body_runs (a : Stored s.heap base pool x next) (a' : Chains base' x.query)
    (inc : Seed.Contains base' s.heap)
    (ptr : s.reg cursor = .ptr x.addr) :
    ∃ t r, body.Runs s t (Phase.ticks r+26) s.size ∧ t.heap = commit s.heap x r ∧
      t.reg cursor = next ∧ t.reg null = s.reg null ∧ Sound x r := by
  obtain ⟨pre,cur,nul⟩ := load_runs a.cell ptr
  let u := stage s x.data
  have ready := a.args s
  have physical := a'.extend inc
  obtain ⟨v,r,run,eq,hit⟩ := hit_runs (s:=u.base (R:=PtrRegs) (K:=2)) ready physical
  let w := v.extend (u.extra (R:=PtrRegs) (K:=2))
  have mid : (ptrBridgeSearchRoutine.bank 2).Runs u w (Phase.ticks r) s.size := by
    have go := ptrBridgeSearchRoutine.bank_runs (u.extra (R:=PtrRegs) (K:=2)) run
    rw [Store.extend_base] at go;exact go
  have hw : w.heap = s.heap := eq
  have cp : w.reg cursor = .ptr x.addr := by
    simpa [w,Store.extend,Queue.cursor,Store.extra] using (show u.reg cursor = .ptr x.addr from cur.trans ptr)
  have np : w.reg null = s.reg null := by
    simpa [w,Store.extend,null,Store.extra] using (show u.reg null = s.reg null from nul)
  obtain ⟨t,done,out,link,keep⟩ := finish_runs (s:=w) (r:=r) (x:=x) (base:=base)
    (pool:=pool) (next:=next) (hw.symm ▸ a) cp
    ((Banks.left_reg ..).trans hit.left) ((Banks.left_reg ..).trans hit.right)
  have size : w.size = s.size := congrArg (fun f => f.keys.card) hw
  exact ⟨t,r,(Routine.seq_runs null pre (Routine.seq_runs null mid done)).mono
    (by omega) (by change max s.size (max s.size w.size) ≤ _;omega),
    by rw [out,hw],link,keep.trans np,v,hit⟩


end Tagged

end DCH.Unified.Merger.DisjointRetarget
