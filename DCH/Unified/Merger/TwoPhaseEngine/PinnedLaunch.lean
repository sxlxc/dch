module
public import DCH.Unified.Merger.TwoPhaseEngine.PinnedSetup
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

open ColumnRay CertRefine SymbolicApply DisjointCoreCreate.Anchors
open DisjointCoreTwoPhase.Scan
namespace Wing

open FingerTree24Mut
variable {S T : Finset Point} {G : Finset Shortcut} {c : PointCertificate S T G}
  {x : Data} {f h g : Heap} {sd back : Bool} {τ : Params} {j : ColumnRay.Shot}
  {cur : Word} {s : State}

open ColumnRay.Exact
theorem primePinned_runs {u : Splitter.Mem} (p : Setup x sd τ f c j back) (pr : Present h j back)
    (heap : u.heap = j.armed back cur h) (inc : Seed.Contains f u.heap)
    (pos : u.reg 0 = .ptr j.site.addr) :
    ∃ t, ((prime back).toRoutine 27).Runs u t 15 u.size ∧ t.reg 0 = u.reg 0 ∧
      t.heap = j.armed back cur (j.filled h) := by
  obtain ⟨row,lk,finish⟩ := pr.line
  obtain ⟨a,b,ra,link,rb,pay⟩ := p.neighbor
  have site : u.heap.lookup j.site.addr =
      some (j.header (j.startL back cur) (j.startR back cur)) := by rw [heap];exact Finmap.lookup_insert _
  have bound : u.heap.lookup (j.bound back).addr = some (boundRow (j.bound back) j.stop) :=
    by rw [heap];exact (Finmap.lookup_insert_of_ne _ p.apart.symm).trans pr.bound
  have rd : u.heap.lookup j.line.addr = some row :=
    by rw [heap];exact (Finmap.lookup_insert_of_ne _ p.head.symm).trans lk
  have hdr : j.header (j.startL back cur) (j.startR back cur) (boundField back) =
      .ptr (j.bound back).addr := by cases back <;> rfl
  have line : boundRow (j.bound back) j.stop 2 = .ptr j.line.addr := by
    change DCH.Unified.JoinDelete.optPtr ((j.bound back).line.map Line.addr) = _
    rw [p.line];rfl
  have pt : boundRow (j.bound back) j.stop 1 = .ptr (DisjointCoreCreate.Anchors.endpoint back j.line.a j.line.b).cache :=
    by rw [←p.pivot];rfl
  have loc : boundRow (j.bound back) j.stop 4 = .ptr (j.bound back).vertex.addr := rfl
  let y := (((((u.put 6 (.ptr (j.bound back).addr)).put 4 (.ptr j.line.addr)).put 1
    (.ptr (DisjointCoreCreate.Anchors.endpoint back j.line.a j.line.b).cache)).put 2 (.ptr (j.bound back).vertex.addr)).put 2
    (.ptr (DisjointCoreCreate.Anchors.endpoint (!back) j.line.a j.line.b).addr)).put 2 (.ptr (DisjointCoreCreate.Anchors.endpoint (!back) j.line.a j.line.b).cache)
  let t : Splitter.Mem := ⟨y.reg,j.filled u.heap⟩
  have aa := inc _ _ ra
  have bb := inc _ _ rb
  have ex : (prime back).exec u = some t := by
    cases back <;> simp [DisjointCoreCreate.Anchors.endpoint] at link bb pay pt <;>
      simp +decide [prime,Step.seqList,Step.exec,Store.put,pos,site,hdr,bound,line,pt,loc,
        aa,bb,link,pay,rd,t,y,Shot.filled,finish,DisjointCoreCreate.Anchors.endpoint]
  refine ⟨_,(Step.sound _ _ ex).1.mono (by cases back <;> decide) le_rfl,rfl,?_⟩
  change j.filled u.heap = _
  rw [heap,Shot.filled,Shot.armed,Finmap.insert_insert_of_ne _ p.head]
  rfl

theorem launchPinned_runs (p : Setup x sd τ f c j back)
    (pr : Present s.heap j back) (inc : Seed.Contains f s.heap) (aim : Target s j back cur) :
    ∃ t, (launchAt back).Runs s t 21 s.size ∧ saved t = saved s ∧
      (low t).reg 0 = .ptr j.site.addr ∧ t.heap = j.armed back cur (j.filled s.heap) ∧
      Present (j.filled s.heap) j back := by
  obtain ⟨u,one,hu,su,ptr⟩ := loadSite_runs pr aim
  have change₀ : Changes (j.cells back) s.heap u.heap := by
    rw [hu];exact .write .refl (by simp [Shot.cells]) (Finmap.mem_of_lookup_eq_some pr.site) _
  obtain ⟨v,run,root,hv⟩ := primePinned_runs (u:=low u) p pr hu (change₀.contains inc p.off) ptr
  obtain ⟨t,go,out,keep⟩ := embed_runs (s:=u) run
  refine ⟨_,(Routine.seq_runs (port 27) one go).mono le_rfl (max_le le_rfl one.output_size),
    keep.trans su,by rw [out,root,ptr],(congrArg Store.heap out).trans hv,?_,?_,?_⟩
  · exact (Finmap.lookup_insert_of_ne _ p.head).trans pr.site
  · exact (Finmap.lookup_insert_of_ne _ p.other).trans pr.bound
  exact ⟨_,Finmap.lookup_insert _,by funext i;fin_cases i <;> rfl⟩



end Wing
end DCH.Unified.Merger.TwoPhaseEngine
