module
public import DCH.Unified.Merger.ColumnRay.FireAt
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay.Exact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open scoped Classical
open DisjointCoreFront CertRefine PerturbCmp SymbolicApply DisjointCoreCreate.Anchors
open DisjointCoreTwoPhase.Scan

variable {S T : Finset Point} {G : Finset Shortcut} {c : PointCertificate S T G}
  {x : Data} {f frame l r : Rows} {sd : Bool} {τ : Params} {a b : Shot} {v : Window}
  {s : StoreCol} {q z : ℕ}

def bothAt : Program := .seq (port 27) (fireAt true) (fireAt false)

structure Output (x : Data) (sd : Bool) (τ : Params) (f frame : Rows) (c : PointCertificate S T G)
    (a b : Shot) (v : Window) (t : StoreCol) (q z : ℕ) : Prop where
  heaps : ∃ l r mid rest, t.heap = l ∪ r ∪ rest ∧ l.Disjoint r ∧ (l ∪ r).Disjoint rest ∧
    Pair t v l r q z ∧ Changes (a.cells true) frame mid ∧
    Changes (b.cells false) mid rest ∧ (∀ i, i ∈ rest ↔ i ∈ frame) ∧ Seed.Contains f rest
  left : Done x sd τ c a true t.heap
  right : Done x sd τ c b false t.heap

theorem bothAt_runs (site : Site x sd τ f frame c a b v)
    (heap : s.heap = l ∪ r ∪ frame) (dl : l.Disjoint r) (df : (l ∪ r).Disjoint frame)
    (pair : Pair s v l r q z)
    (ha : bankRegs s 10 = .ptr a.site.addr) (hb : bankRegs s 11 = .ptr b.site.addr)
    (pa : bankRegs s 12 = .ptr v.l.addr) (pb : bankRegs s 13 = .ptr v.r.addr) :
    ∃ t k, bothAt.Runs s t k s.size ∧ Output x sd τ f frame c a b v t q z ∧
      1+k ≤ rayCost x sd τ c a b v := by
  obtain ⟨lp,lo,rp,ro⟩ := site.paths
  have la : Target s a true (.ptr v.l.addr) := ⟨ha,pa⟩
  have sub := included heap df
  have inc : Seed.Contains f s.heap := fun _ _ h => sub _ _ (site.sub _ _ h)
  obtain ⟨u,k,one,ku,cu,left,cl⟩ := fireAt_runs site.live site.inj site.left
    (site.fst.mono sub) inc la lp lo
  obtain ⟨mid,hu,du,cm⟩ := cu.frame heap df site.fst.mem
  have next := site.snd.keep cm site.sep.symm
  have ra : Target u b false (.ptr v.r.addr) :=
    ⟨(congrFun (bank_keep ku) 11).trans hb,(congrFun (bank_keep ku) 13).trans pb⟩
  obtain ⟨t,k',two,kt,ct,right,cr⟩ := fireAt_runs site.live site.inj site.right
    (next.mono (included hu du)) (cu.contains inc site.left.off) ra rp ro
  obtain ⟨rest,ht,dt,ce⟩ := ct.frame hu du next.mem
  have out := pair.keep (t:=t) ((bank_keep kt).trans (bank_keep ku))
  exact ⟨_,_,(Routine.seq_runs (port 27) one two).mono le_rfl (max_le le_rfl one.output_size),
    ⟨⟨l,r,mid,rest,ht,dl,dt,out,cm,ce,fun i => (ce.mem i).trans (cm.mem i),
      ce.contains (cm.contains site.sub site.left.off) site.right.off⟩,left.keep ct site.sep,right⟩,
    site.cost cl cr⟩

end DCH.Unified.Merger.ColumnRay.Exact
