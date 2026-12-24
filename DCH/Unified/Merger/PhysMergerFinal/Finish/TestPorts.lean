module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.NamedPorts
public import DCH.Unified.Merger.PhysMergerFinal.Finish.KeptHeaders
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Boundary
open FingerTree24Mut (Step)
open TieBookWrapper (bit)
abbrev Mem := Store 8 10
abbrev Code := Routine 8 10
variable {s : Mem} {east : Bool} {z : SiteData} {v : Loc} {opt : Option SiteData}

def answer (b : Bool) : Code := (Step.const (if b then 1 else 0) 7).toRoutine 2
def query : Code := ifEq 4 6 (ifEq 5 1 (answer true) (answer false)) (answer false)
def fetch (east : Bool) : Step 8 10 :=
  .seqList [.read 0 (if east then 2 else 3) 3,.read 3 0 4,.read 3 4 5,.const 0 6]
def test (east : Bool) : Code := ifEq 0 2 (answer false) (.seq 2 ((fetch east).toRoutine 2) query)

theorem write_answer (s : Mem) (b : Bool) :
    (answer b).Runs s (s.put 7 (bit b)) 1 s.size := (Step.sound _ _ rfl).1

theorem query_runs {d : BoundRec} (kind : s.reg 4 = .scalar d.kind.code)
    (addr : s.reg 5 = .ptr d.vertex.addr) (vertex : s.reg 1 = .ptr v.addr)
    (zero : s.reg 6 = .scalar 0) {b : Bool}
    (hit : b = true ↔ d.kind = .equality ∧ d.vertex.addr = v.addr) :
    query.Runs s (s.put 7 (bit b)) 3 s.size := by
  have k : s.reg 4 = s.reg 6 ↔ d.kind = .equality := by
    rw [kind,zero]
    cases d.kind <;> norm_num [Kind.code]
  have p : s.reg 5 = s.reg 1 ↔ d.vertex.addr = v.addr := by simp [addr,vertex]
  by_cases e : s.reg 4 = s.reg 6
  · by_cases h : s.reg 5 = s.reg 1
    · rw [hit.mpr ⟨k.mp e,p.mp h⟩]
      exact (ifEq_true e (ifEq_true h (write_answer s true))).mono le_rfl (by simp)
    have off : b = false := Bool.eq_false_iff.mpr fun eq => h (p.mpr (hit.mp eq).2)
    rw [off]
    exact (ifEq_true e (ifEq_false h (write_answer s false))).mono le_rfl (by simp)
  have off : b = false := Bool.eq_false_iff.mpr fun eq => e (k.mpr (hit.mp eq).1)
  rw [off]
  exact (ifEq_false e (write_answer s false)).mono (by decide) (by simp)

def readable (h : TieBookWrapper.Heap) (east : Bool) (z : SiteData) :=
  Indexing.Reads h z ∧ h.lookup (face east z).addr = some (boundRow (face east z))

theorem test_runs (site : s.reg 0 = optPtr (opt.map SiteData.addr)) (nil : s.reg 2 = .nil)
    (vertex : s.reg 1 = .ptr v.addr) (stored : ∀ z ∈ opt, readable s.heap east z) {b : Bool}
    (hit : b = true ↔ detects east opt v) :
    ∃ t, (test east).Runs s t 12 s.size ∧ t.heap = s.heap ∧ t.reg 7 = bit b := by
  cases opt with
  | none =>
    have no : b = false := Bool.eq_false_iff.mpr (by simp [hit,detects])
    subst b
    exact ⟨_,(ifEq_true (site.trans nil.symm) (write_answer s false)).mono (by decide)
      (by simp),rfl,by simp [Store.put]⟩
  | some z =>
    change s.reg 0 = .ptr z.addr at site
    have ne : s.reg 0 ≠ s.reg 2 := by simp [site,nil]
    obtain ⟨⟨_,_,_,_,hdr⟩,bd⟩ := stored z rfl
    let d := face east z
    let u := (((s.put 3 (.ptr d.addr)).put 4 (.scalar d.kind.code)).put
      5 (.ptr d.vertex.addr)).put 6 (.scalar 0)
    have exec : (fetch east).exec s = some u := by
      cases east
      · have lk : s.heap.lookup z.hi.addr = some (boundRow z.hi) := bd
        simp [fetch,Step.seqList,Step.exec,site,hdr,lk,siteRow,boundRow,u,d,face,Store.put]
      · have lk : s.heap.lookup z.lo.addr = some (boundRow z.lo) := bd
        simp [fetch,Step.seqList,Step.exec,site,hdr,lk,siteRow,boundRow,u,d,face,Store.put]
    have read : ((fetch east).toRoutine 2).Runs s u 7 s.size := (Step.sound _ _ exec).1
    have check : b = true ↔ d.kind = .equality ∧ d.vertex.addr = v.addr := by
      simpa [d,detects] using hit
    have call := query_runs (s:=u) (by simp [u,Store.put]) (by simp [u,Store.put])
      (by simp [u,Store.put,vertex]) (by simp [u,Store.put]) check
    exact ⟨_,(ifEq_false ne (Routine.seq_runs 2 read call)).mono (by decide)
      (by change max s.size (max s.size s.size) ≤ s.size;simp),rfl,by simp [Store.put]⟩

end Boundary

end DCH.Unified.Merger.PhysMergerFinal.Finish
