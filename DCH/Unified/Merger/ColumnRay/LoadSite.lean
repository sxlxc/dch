module
public import DCH.Unified.Merger.ColumnRay.Engine
public import DCH.Unified.Merger.ColumnRay.PaddedCredit
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay.Exact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open PerturbCmp
open scoped Classical

open DisjointCoreFront CertRefine SymbolicApply DisjointCoreCreate.Anchors
open DisjointCoreTwoPhase.Scan

def pivot (back : Bool) : Fin 32 := if back then 12 else 13
def loadSite (back : Bool) : Step R_tp 10 := .seqList [
  .copy (high (sitePort back)) (port 0),.copy (high (pivot back)) (port 1),
  .write (port 0) (outer back) (port 1)]

def Target (s : StoreCol) (j : Shot) (back : Bool) (cur : Word) :=
  bankRegs s (sitePort back) = .ptr j.site.addr ∧ bankRegs s (pivot back) = cur

variable {s : StoreCol} {j : Shot} {back : Bool} {cur : Word}

theorem loadSite_runs (pr : Present s.heap j back) (aim : Target s j back cur) :
    ∃ t, ((loadSite back).toRoutine (port 27)).Runs s t 5 s.size ∧
      t.heap = j.armed back cur s.heap ∧ saved t = saved s ∧ (low t).reg 0 = .ptr j.site.addr := by
  obtain ⟨hd,at_⟩ := aim
  let u := s.put (port 0) (.ptr j.site.addr)
  let y := u.put (port 1) cur
  let t : StoreCol := ⟨y.reg,j.armed back cur s.heap⟩
  have g : u.reg (high (pivot back)) = cur :=
    (Function.update_of_ne (apart _ _) ..).trans at_
  have p : y.reg (port 0) = .ptr j.site.addr :=
    Function.update_of_ne (Fusion.ports (i:=0) (j:=1) (by decide)) cur u.reg
  have eq : Function.update (j.header j.l j.r) (outer back) cur =
      j.header (j.startL back cur) (j.startR back cur) := by
    funext i;cases back <;> fin_cases i <;> rfl
  have first : (Step.copy (high (sitePort back)) (port 0)).exec s = some u := by
    change s.reg (high (sitePort back)) = _ at hd
    simp [Step.exec,u,hd]
  have second : (Step.copy (high (pivot back)) (port 1)).exec u = some y := by
    simp [Step.exec,g,y]
  have ex : (loadSite back).exec s = some t := by
    refine Step.exec_seq first (Step.exec_seq second ?_)
    change (Step.write (port 0) (outer back) (port 1)).exec y = _
    rw [Step.exec_write _ _ _ p pr.site]
    change some (Store.mk y.reg (s.heap.insert j.site.addr
      (Function.update (j.header j.l j.r) (outer back) cur))) = _
    rw [eq];rfl
  refine ⟨_,(Step.sound _ _ ex).1,rfl,?_,p⟩
  funext i
  change y.reg (slot i) = s.reg (slot i)
  simp [y,u,Store.put,apart]


def launchAt (back : Bool) : Program := .seq (port 27) ((loadSite back).toRoutine (port 27))
  (embed ((prime back).toRoutine 27))
def fireAt (back : Bool) : Program := .seq (port 27) (launchAt back) (rayRoutine back)
variable {S T : Finset Point} {G : Finset Shortcut} {c : PointCertificate S T G}
  {x : Data} {f : Rows} {sd : Bool} {τ : Params}

theorem launchAt_runs (p : Plan x sd τ f c j back vs)
    (pr : Present s.heap j back) (inc : Seed.Contains f s.heap) (aim : Target s j back cur) :
    ∃ t, (launchAt back).Runs s t 21 s.size ∧ saved t = saved s ∧
      (low t).reg 0 = .ptr j.site.addr ∧ t.heap = j.armed back cur (j.filled s.heap) ∧
      Present (j.filled s.heap) j back := by
  obtain ⟨u,one,hu,su,ptr⟩ := loadSite_runs pr aim
  have change₀ : Changes (j.cells back) s.heap u.heap := by
    rw [hu];exact .write .refl (by simp [Shot.cells]) (Finmap.mem_of_lookup_eq_some pr.site) _
  obtain ⟨v,run,root,hv⟩ := prime_runs (u:=low u) p pr hu (change₀.contains inc p.off) ptr
  obtain ⟨t,go,out,keep⟩ := embed_runs (s:=u) run
  refine ⟨_,(Routine.seq_runs (port 27) one go).mono le_rfl (max_le le_rfl one.output_size),
    keep.trans su,by rw [out,root,ptr],(congrArg Store.heap out).trans hv,?_,?_,?_⟩
  · exact (Finmap.lookup_insert_of_ne _ p.head).trans pr.site
  · exact (Finmap.lookup_insert_of_ne _ p.other).trans pr.bound
  exact ⟨_,Finmap.lookup_insert _,by funext i;fin_cases i <;> rfl⟩


end DCH.Unified.Merger.ColumnRay.Exact
